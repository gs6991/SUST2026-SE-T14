import pandas as pd
import matplotlib.pyplot as plt
import matplotlib.patches as mpatches
from collections import deque
import tkinter as tk
from tkinter import ttk, messagebox, filedialog, Scrollbar
import ttkbootstrap as tb

# ===================== 任务数据类 =====================
class Task:
    def __init__(self, name, a, m, b):
        self.name = name
        self.a = float(a)
        self.m = float(m)
        self.b = float(b)
        self.te = (a + 4*m + b)/6
        self.predecessors = []
        self.successors = []
        self.es = 0.0
        self.ef = 0.0
        self.ls = 0.0
        self.lf = 0.0
        self.tf = 0.0
        self.is_critical = False

# ===================== PERT核心计算逻辑 =====================
def topological_sort(tasks):
    in_degree = {task: len(task.predecessors) for task in tasks.values()}
    queue = deque([task for task in tasks.values() if in_degree[task] == 0])
    topo_order = []
    while queue:
        current = queue.popleft()
        topo_order.append(current)
        for succ in current.successors:
            in_degree[succ] -= 1
            if in_degree[succ] == 0:
                queue.append(succ)
    if len(topo_order) != len(tasks):
        raise ValueError("任务存在循环依赖！")
    return topo_order

def calculate_es_ef(topo_order):
    for task in topo_order:
        task.es = 0.0 if not task.predecessors else max(pred.ef for pred in task.predecessors)
        task.ef = task.es + task.te

def calculate_ls_lf(topo_order, project_duration):
    for task in reversed(topo_order):
        task.lf = project_duration if not task.successors else min(succ.ls for succ in task.successors)
        task.ls = task.lf - task.te
        task.tf = task.ls - task.es
        task.is_critical = abs(task.tf) < 1e-6

def get_critical_path(tasks):
    critical_tasks = sorted([t for t in tasks.values() if t.is_critical], key=lambda x: x.es)
    return [t.name for t in critical_tasks]

def calculate_min_workers(tasks):
    if not tasks: return 0
    time_points = set()
    task_schedule = {}
    for task in tasks.values():
        time_points.add(task.es)
        time_points.add(task.ef)
        task_schedule[task.name] = (task.es, task.ef)
    time_points = sorted(time_points)
    max_workers = 0
    for i in range(len(time_points)-1):
        s, e = time_points[i], time_points[i+1]
        cnt = sum(1 for se in task_schedule.values() if se[0] <= s and se[1] >= e)
        max_workers = max(max_workers, cnt)
    return max_workers

# 自定义人数分配任务
def generate_task_allocation(tasks, custom_worker_num):
    allocation = []
    workers = [f"人员{i+1}" for i in range(custom_worker_num)]
    worker_available = {w:0.0 for w in workers}
    sorted_tasks = sorted(tasks.values(), key=lambda x: x.es)
    
    for task in sorted_tasks:
        available_workers = sorted(
            [w for w,t in worker_available.items() if t <= task.es],
            key=lambda x: worker_available[x]
        )
        if available_workers:
            worker = available_workers[0]
        else:
            worker = min(worker_available, key=worker_available.get)
        
        start = max(worker_available[worker], task.es)
        end = start + task.te
        allocation.append([worker, task.name, round(start,1), round(end,1)])
        worker_available[worker] = end
    return allocation

# ===================== GUI主界面 =====================
class PERTGUI:
    def __init__(self, root):
        self.root = root
        self.root.title("PERT项目进度管理系统")
        self.root.geometry("1080x820")
        self.tasks = {}
        self.critical_path = []
        self.project_duration = 0
        self.min_workers = 0
        self.allocation = []

        self.notebook = ttk.Notebook(root)
        self.notebook.pack(fill=tk.BOTH, expand=tk.YES, padx=10, pady=10)

        self.input_frame = ttk.Frame(self.notebook)
        self.notebook.add(self.input_frame, text="任务输入&人员设置")
        self.create_input_tab()

        self.result_frame = ttk.Frame(self.notebook)
        self.notebook.add(self.result_frame, text="计算结果")
        self.create_result_tab()

    # ===================== 输入界面 =====================
    def create_input_tab(self):
        ttk.Label(self.input_frame, text="任务列表", font=("微软雅黑",12,"bold")).grid(row=0,column=0,columnspan=4,pady=5)
        self.task_tree = ttk.Treeview(self.input_frame, columns=("name","a","m","b"), show="headings", height=7)
        self.task_tree.heading("name", text="任务名称")
        self.task_tree.heading("a", text="乐观时间")
        self.task_tree.heading("m", text="最可能时间")
        self.task_tree.heading("b", text="悲观时间")
        self.task_tree.grid(row=1,column=0,columnspan=4,sticky=tk.NSEW,padx=5)

        ttk.Label(self.input_frame, text="任务名：").grid(row=2,column=0,pady=5)
        self.task_name = ttk.Entry(self.input_frame)
        self.task_name.grid(row=2,column=1,pady=5)

        ttk.Label(self.input_frame, text="乐观a：").grid(row=3,column=0,pady=5)
        self.a_val = ttk.Entry(self.input_frame)
        self.a_val.grid(row=3,column=1,pady=5)

        ttk.Label(self.input_frame, text="最可能m：").grid(row=2,column=2,pady=5)
        self.m_val = ttk.Entry(self.input_frame)
        self.m_val.grid(row=2,column=3,pady=5)

        ttk.Label(self.input_frame, text="悲观b：").grid(row=3,column=2,pady=5)
        self.b_val = ttk.Entry(self.input_frame)
        self.b_val.grid(row=3,column=3,pady=5)

        ttk.Button(self.input_frame, text="添加任务", command=self.add_task).grid(row=4,column=0,pady=5)
        ttk.Button(self.input_frame, text="清空任务", command=self.clear_task).grid(row=4,column=1,pady=5)

        ttk.Label(self.input_frame, text="\n任务依赖（无前置留空，多任务逗号分隔）", font=("微软雅黑",10)).grid(row=5,column=0,columnspan=4)
        self.depend_tree = ttk.Treeview(self.input_frame, columns=("task","pre"), show="headings", height=4)
        self.depend_tree.heading("task", text="任务")
        self.depend_tree.heading("pre", text="前置任务")
        self.depend_tree.grid(row=6,column=0,columnspan=4,sticky=tk.NSEW,padx=5)

        ttk.Label(self.input_frame, text="当前任务：").grid(row=7,column=0,pady=5)
        self.cur_task = ttk.Combobox(self.input_frame, values=list(self.tasks.keys()))
        self.cur_task.grid(row=7,column=1,pady=5)

        ttk.Label(self.input_frame, text="前置任务：").grid(row=7,column=2,pady=5)
        self.pre_task = ttk.Entry(self.input_frame)
        self.pre_task.grid(row=7,column=3,pady=5)
        ttk.Button(self.input_frame, text="设置依赖", command=self.set_depend).grid(row=8,column=0,columnspan=2,pady=5)

        ttk.Separator(self.input_frame,orient='horizontal').grid(row=9,column=0,columnspan=4,pady=8,sticky="ew")
        ttk.Label(self.input_frame, text="项目施工人员设置", font=("微软雅黑",11,"bold")).grid(row=10,column=0,columnspan=4)
        
        self.worker_mode = tk.StringVar(value="auto")
        ttk.Radiobutton(self.input_frame, text="自动计算最少人数（默认）", variable=self.worker_mode, value="auto").grid(row=11,column=0,columnspan=2,pady=3)
        ttk.Radiobutton(self.input_frame, text="自定义增加人员数量", variable=self.worker_mode, value="custom").grid(row=11,column=2,columnspan=2,pady=3)

        ttk.Label(self.input_frame, text="指定总人数：").grid(row=12,column=0,pady=5)
        self.custom_worker_entry = ttk.Entry(self.input_frame)
        self.custom_worker_entry.grid(row=12,column=1,pady=5)
        ttk.Label(self.input_frame, text="（人数≥最少人数）").grid(row=12,column=2,columnspan=2)

        ttk.Button(self.input_frame, text="开始PERT计算", command=self.calculate_pert).grid(row=13,column=0,columnspan=2,pady=10)
        ttk.Button(self.input_frame, text="导出Excel报告", command=self.export_excel).grid(row=13,column=2,columnspan=2,pady=10)

    def add_task(self):
        name = self.task_name.get().strip()
        try:
            a = float(self.a_val.get())
            m = float(self.m_val.get())
            b = float(self.b_val.get())
        except:
            messagebox.showerror("错误","请输入有效数字！")
            return
        if not name or name in self.tasks:
            messagebox.showerror("错误","任务名重复或为空！")
            return
        self.tasks[name] = Task(name,a,m,b)
        self.task_tree.insert("",tk.END,values=(name,a,m,b))
        self.cur_task.config(values=list(self.tasks.keys()))
        self.task_name.delete(0,tk.END)
        self.a_val.delete(0,tk.END)
        self.m_val.delete(0,tk.END)
        self.b_val.delete(0,tk.END)

    def clear_task(self):
        self.tasks.clear()
        for item in self.task_tree.get_children():
            self.task_tree.delete(item)
        for item in self.depend_tree.get_children():
            self.depend_tree.delete(item)
        self.cur_task.config(values=[])

    def set_depend(self):
        task = self.cur_task.get()
        pre = self.pre_task.get().strip()
        if not task or task not in self.tasks:
            messagebox.showerror("错误","请选择有效任务！")
            return
        self.depend_tree.insert("",tk.END,values=(task,pre))
        if pre:
            pre_list = [p.strip() for p in pre.split(",")]
            for p in pre_list:
                if p in self.tasks:
                    # 修复依赖设置BUG
                    self.tasks[task].predecessors.append(self.tasks[p])
                    self.tasks[p].successors.append(self.tasks[task])

    # ===================== 结果界面（修复字体：整数10，无小数） =====================
    def create_result_tab(self):
        # 核心修复：字体大小改为整数 10，彻底解决报错！
        self.result_text = tk.Text(self.result_frame, font=("Consolas", 10), height=32)
        scroll = Scrollbar(self.result_frame, command=self.result_text.yview)
        self.result_text.config(yscrollcommand=scroll.set)
        scroll.pack(side=tk.RIGHT,fill=tk.Y)
        self.result_text.pack(fill=tk.BOTH,expand=tk.YES,padx=5,pady=5)

        ttk.Button(self.result_frame, text="绘制甘特图", command=self.show_gantt).pack(pady=5)
        ttk.Button(self.result_frame, text="清空结果", command=lambda: self.result_text.delete(1.0,tk.END)).pack(pady=5)

    # ===================== 核心计算 =====================
    def calculate_pert(self):
        if not self.tasks:
            messagebox.showerror("错误","请先添加任务！")
            return
        try:
            topo = topological_sort(self.tasks)
            calculate_es_ef(topo)
            self.project_duration = max(t.ef for t in self.tasks.values())
            calculate_ls_lf(topo, self.project_duration)
            self.critical_path = get_critical_path(self.tasks)
            self.min_workers = calculate_min_workers(self.tasks)

            if self.worker_mode.get() == "auto":
                use_worker = self.min_workers
            else:
                input_num = int(self.custom_worker_entry.get())
                if input_num < self.min_workers:
                    messagebox.showerror("人数错误",f"项目最少需要{self.min_workers}人！")
                    return
                use_worker = input_num

            self.allocation = generate_task_allocation(self.tasks, use_worker)
            self.show_result()
            messagebox.showinfo("完成",f"使用人数：{use_worker}人")
            self.notebook.select(1)
        except Exception as e:
            messagebox.showerror("错误",str(e))

    # ===================== 纯空格对齐 无方框 =====================
    def show_result(self):
        self.result_text.delete(1.0,tk.END)
        res = "="*75 + "\n"
        res += "           PERT计算报告\n"
        res += "="*75 + "\n\n"

        res += "【任务详细信息】\n"
        task_data = []
        for t in self.tasks.values():
            task_data.append([
                t.name, f"{t.a:.1f}", f"{t.m:.1f}", f"{t.b:.1f}",
                f"{t.te:.1f}", f"{t.es:.1f}", f"{t.ef:.1f}",
                f"{t.ls:.1f}", f"{t.lf:.1f}", f"{t.tf:.1f}",
                "是" if t.is_critical else "否"
            ])
        headers = ["任务","a","m","b","期望工期","ES","EF","LS","LF","时差","关键任务"]
        col_widths = [4,5,5,5,8,5,5,5,5,5,6]

        line = "".join(h.ljust(col_widths[i]) for i,h in enumerate(headers))
        res += line + "\n"
        res += "".join("-"*w for w in col_widths) + "\n"
        for row in task_data:
            res += "".join(v.ljust(col_widths[i]) for i,v in enumerate(row)) + "\n"
        res += "\n"

        res += f"关键路径：{' → '.join(self.critical_path)}\n"
        res += f"项目总工期：{self.project_duration:.1f}\n"
        res += f"最少人数：{self.min_workers} 人\n\n"

        res += "【人员分配】\n"
        res += "负责人员  任务名称  开始时间  完成时间\n"
        res += "-"*36 + "\n"
        for row in self.allocation:
            res += f"{row[0]:<8}{row[1]:<8}{row[2]:<10}{row[3]:.1f}\n"

        self.result_text.insert(tk.END,res)

    # ===================== 甘特图 =====================
    def show_gantt(self):
        if not self.tasks:
            messagebox.showerror("错误","请先计算！")
            return
        plt.rcParams["font.sans-serif"] = ["SimHei"]
        plt.rcParams['axes.unicode_minus'] = False
        fig, ax = plt.subplots(figsize=(12,6))
        y=0
        for task in sorted(self.tasks.values(),key=lambda x:x.es):
            color="red" if task.is_critical else "skyblue"
            ax.barh(y, task.te, left=task.es, color=color, edgecolor="black")
            ax.text(task.es+task.te/2,y,task.name,ha="center")
            y+=1
        ax.legend(handles=[mpatches.Patch(color='red',label='关键任务'),mpatches.Patch(color='skyblue',label='非关键任务')])
        ax.set_title("项目甘特进度图")
        ax.set_xlabel("时间")
        plt.tight_layout()
        plt.show()

    # ===================== 导出Excel =====================
    def export_excel(self):
        if not self.tasks:
            messagebox.showerror("错误","无数据！")
            return
        path = filedialog.asksaveasfilename(defaultextension=".xlsx", filetypes=[("Excel文件","*.xlsx")])
        if not path: return
        with pd.ExcelWriter(path, engine="openpyxl") as writer:
            task_data = [[t.name,t.a,t.m,t.b,round(t.te,1),round(t.es,1),round(t.ef,1),round(t.ls,1),round(t.lf,1),round(t.tf,1),"是"if t.is_critical else"否"]for t in self.tasks.values()]
            pd.DataFrame(task_data,columns=["任务","a","m","b","期望工期","ES","EF","LS","LF","总时差","关键任务"]).to_excel(writer,index=False)
        messagebox.showinfo("成功","Excel报告导出完成！")

# ===================== 启动程序 =====================
if __name__ == "__main__":
    root = tb.Window(themename="cosmo")
    app = PERTGUI(root)
    root.mainloop()