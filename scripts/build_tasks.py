"""Build the local task index, with a checked crosswalk to every proof section."""
import json
from pathlib import Path
import re

root=Path(__file__).resolve().parents[1]
tasks=root/"Tasks"
groups=[
    {"id":"F","title":"公共基础"},
    {"id":"RZ","title":"Riesz 势"},
    {"id":"G","title":"几何归约"},
    {"id":"B","title":"弦序认证"},
    {"id":"M","title":"主定理"},
]
rows=[]
source_file=root/"docs/自包含形式化说明.md"
source_ids=set(re.findall(r"^### ([FSCRMNG]\d{2})\s",source_file.read_text(encoding="utf-8"),re.M))
assert len(source_ids)==78


def add(identifier,group,directory,module,statement,solpart,deps,sources,**extra):
    card=f"Tasks/{directory}/{identifier}.md"
    heading=(root/card).read_text(encoding="utf-8-sig").splitlines()[0]
    assert heading.startswith("# "+identifier+" "), (card,heading)
    leaf=solpart[0]
    path=f"FivePointMonotone/Solutions/{directory}/{leaf}.lean"
    rows.append(dict(id=identifier,title=heading[len(identifier)+3:],group=group,
                     statement=f"FivePointMonotone.{statement}",
                     module=f"FivePointMonotone.TaskStatements.{module.removeprefix('FivePointMonotone.TaskStatements.')}",
                     card=card,deps=deps.split(),sources=sources.split(),
                     status="statement",solution=path,
                     solutionModule=f"FivePointMonotone.Solutions.{directory}.{leaf}",
                     delivery=f"FivePointMonotone.Solutions.{directory}.{solpart[1]}",**extra))

base={
"Foundation":("F",[
("CoreIdentities","","F01"),
("TaylorAndComparison","F-1","F02 F03"),
("LowMomentBounds","F-11","F04"),
("FifthMomentBound","F-11","F05"),
("ContactBounds","F-1 F-2 F-3","F06"),
("MinimumAttainment","F-1 F-2 F-5","F01 F07"),
("GramCongruence","","F08"),
("AntipodalMinimum","F-1 F-7","F09"),
("FiniteTaylorExpansion","","F02"),
("HalflineStrictTaylor","F-9","F02"),
("GramSOSSoundness","F-1 F-7","F04"),
("MixedKernelBound","F-11","F05"),
("SixthMomentBound","F-11","F05"),
("GreatCircleContact","F-1","F09"),
]),
"Riesz":("RZ",[
("MirrorReduction","G-1 G-2 G-13","R01"),
("PlanarReduction","F-1 RZ-1 G-2 G-5","R02"),
("OptimalDiagonal","RZ-10","R04 R05"),
("SmallExponents","F-1 RZ-2 RZ-3 RZ-10 RZ-11","R06 R10"),
("CriticalComparison","RZ-3 RZ-10 RZ-13 RZ-14","R14 R15 R18"),
("CriticalBernsteinPositive","","R16 R17"),
("LargeExponents","F-1 RZ-2 RZ-3 RZ-10 RZ-15","R22 R23 R24 R25"),
("PositivePhaseTransition","F-1 RZ-2 RZ-3 RZ-4 RZ-5 RZ-6 RZ-7 RZ-16","R26 R28 R31"),
("NegativePhaseTransition","F-1 RZ-17","R30 R31"),
("DepthDifferentialBounds","","R03"),
("SmallDividedDifference","","R07 R08 R09"),
("HermiteRemainderOn","","R12 R13 R17"),
("CriticalReferenceEnergy","RZ-3 RZ-10 RZ-12","R11 R12 R17"),
("CriticalReferenceGradient","RZ-3 RZ-10 RZ-12 RZ-13","R13 R17"),
("LargeStripStationaryExclusion","RZ-10","R19 R20 R21"),
("PhaseEndpointSigns","RZ-3","R27"),
("RationalKernelMinimum","F-1 F-3 F-12","R29"),
]),
"Geometry":("G",[
 ("StationaryRank","F-1 G-13","S02"),
 ("StressDecomposition","F-1 G-1 G-13","S03 S04"),
 ("CenteredTriangleParameters","","C02"),
 ("TriangleEdgeComparison","F-7 G-3 G-15 G-16","C05"),
 ("CenteredTriangleReduction","F-1 F-8 G-3 G-4 G-14 G-17","C08"),
 ("OneFixedReduction","F-1 F-2","M01 M02"),
 ("OpenSemicircleExclusion","F-1 G-14 G-18","M03 M05"),
 ("SymmetricClassification","F-1 F-2 F-3 F-5 F-6 F-8 F-14 G-5 G-6 G-7 G-19","M06 M07"),
 ("ThreePointPlaneComparison","F-1 F-2 G-8","G01"),
 ("GaleOrdering","F-1 F-2 F-8 G-1 G-2 G-9 G-13 G-20 G-21","G03"),
 ("GaleLinearIdentities","G-9","G05 G06"),
 ("EqualNeighborScreen","F-1 F-2 F-6 F-7 G-8","G07 G08 N01"),
 ("SphereStationarity","F-1","S01"),
 ("MirrorMidpointAnalysis","F-1","C01"),
 ("CenteredTriangleBranches","G-3","C03"),
 ("CubicRootSumComparison","","C04"),
 ("MirrorPairComparison","G-3 G-14 G-15 G-16","C06 C07"),
 ("CenteredOpenArcDescent","F-1 G-14","M04"),
 ("OrthogonalStabilizerReduction","F-1","F10"),
 ("BisectorSeparation","F-1 F-2 G-8","G02"),
 ("GaleCofactorIdentities","","G04"),
]),
}
for directory,(alias,items) in base.items():
    for i,(name,deps,sources) in enumerate(items,1):
        add(f"{alias}-{i}",alias,directory,directory,f"{directory}.{name}",
            (f"{alias}{i}",f"{alias.lower()}{i}"),deps,sources)

parts=json.loads((tasks/"index.json").read_text(encoding="utf-8"))
assert len(parts)==14
for r in parts:
    f=tasks/r["path"]
    import hashlib
    assert hashlib.sha256(f.read_bytes()).hexdigest()==r["sha256"]
    assert sum(len(w["claims"]) for w in json.loads(f.read_text()))==r["claims"]
assert sum(r["claims"] for r in parts)==15850 and sum(r["witnesses"] for r in parts)==1731

new=[
    ("B01","B","Orders","Orders","OrderCertificate.EnumerationComplete",("B01","b01"),"","N02 N03",
     "完备枚举与规范弦序表",
     "证明所有初筛后、按整体反序取代表的十边弱序，恰为 15850 项登记表中的元素。输入为前驱关系、等长初筛和反序的共享定义，输出含表的去重与完备性。",
     ["以十位集合掩码表示剩余边。从每步无前驱边中选非空子层，按剩余边数归纳，证明递归既保持二十条严格比较，又枚举每个合法弱序。",
      "把等长邻边的两类筛选写成有限布尔判定，并核对逐层紧编号、整体反序及规范代表。数值表只作固定目标数据，覆盖证明对每个符合 eligible 的数组量化。",
      "检查解码成功、长度与 Nodup，映射到候选文件。独立枚举中的 38829 个带标号弱序及 65 个序理想可作诊断。"]),
    ("B02","B","Orders","Coverage","OrderCertificate.AllBatchesAccepted",("B02","b02"),
     "","N08 N09","全部固定弦序证书的接受定理",
     "输入为 [批次索引](../index.json) 固定的 14 包数据，共 1731 份见证和 15850 条弦序声明。交付 AllBatchesAccepted，在 Lean 中逐包证明解码、计数、审定模型和共享检查器的接受。",
     ["先运行全量原生预验。用 --data --batch 1 至 --data --batch 14 分别重放和定位问题。按索引校验 SHA-256，复用已有见证。",
      "可按包在独立 Lean 模块中证明相应的 batch01 至 batch14。复用解码和整数检查逻辑。每份见证与它覆盖的全部声明同包处理。",
      "在 Solutions/Orders/B02.lean 组装 14 个字段。验收固定的 b02 及其全部传递公理。14 个数据包是同一任务内的重放单位。B05 交付检查器可靠性，B06 交付全域覆盖。"],
     {"witnesses":sum(r["witnesses"] for r in parts),"claims":sum(r["claims"] for r in parts)}),
    ("B03","B","Orders","Lifts","OrderCertificate.GeometricAdmissibility",("B03","b03"),
     "F-1 F-2 F-8 G-10 G-12 G-13","N01 N03","族外极小者产生保留弦序",
     "输入为高阶势和族外极小构型。输出通过两项初筛的规范等级串及一个重编号。两种方向都交付实际构型、同方向的弦序实现和有序 Gale 数据，供以后按证书的方向取用。",
     ["对十条内积取不同值排序并编码连续等级。Realizes 用每对严格比较的双向关系保存等长和次序。",
      "用 G-10 的排序导出二十条严格比较，用 G-12 的邻边平衡排除两种初筛情形。一个自反等级串将整体反序变成非恒等 Gram 自同构。",
      "若原串的反序代表字典序更小，经整体反序同时改变标签。用 G-12 的反序结论给出另一方向的有序 Gale 数据。由点对和及标准族的重编号不变性传递极小性与族外条件。"]),
    ("B04","B","Orders","Lifts","OrderCertificate.TwoFactorLift",("B04","b04"),
     "F-1 F-4 F-5 F-13 G-11","N05 N07","二因子约束由真实构型满足",
     "输入为同向的真实等级串、有序 Gale 数据及前缀增量，模型取二因子。输出满足 twoSystem 全部有效行和坐标支持的实数解。",
     ["按 twoSystem 的坐标次序分别代入 h_C P_e 与 v_D P_e，将掩码数组位置与语义边指标对应。由增量的支持和 P_e 的严格正性证明 Feasible 的三条坐标条件。",
      "逐行展开 Gram 核和外列应力关系。以空前缀的距离系数为一和归一化边力之和为一，证明两组坐标的共享子式行。",
      "证明 distanceRows 的距离、接触、仿射顺序和三点平面不等式。接触阈值由 approvedModel 选取；按 geometry 和 gramOnly 开关处理实际生成的行。保留归并前后有限加权和相等的引理以供 B08 复用。"]),
    ("B07","B","Orders","Lifts","OrderCertificate.PrefixExpansion",("B07","b07"),
     "","N04","弦序的距离与边力增量展开",
     "输入为实现合法弱序的球面构型，以及在实现区间上严格递增、在十条边上为正的边力。输出距离和归一化边力的精确前缀支持、总和与矩阵重建公式。",
     ["对每个等级选择一个代表边，用 Realizes 证明同层内积相等及不同层严格递增。对照 chain，证明非空真前缀按等级边界严格嵌套。",
      "在每个真前缀存放相邻层差，在空集和全集填入端点项，链外取零。最高内积严格小于一，边力沿层严格增加且最低边力为正，所以支持恰由链给出。",
      "逐边分别从最高内积和最低边力做望远镜求和，核对分母为最高边力且严格正。距离对角项直接由单位球面条件给出。"]),
    ("B08","B","Orders","Lifts","OrderCertificate.ThreeFactorLift",("B08","b08"),
     "F-1 F-2 F-4 F-5 F-13 G-11 G-12","N06 N07","三因子约束及强化行由真实构型满足",
     "输入为同向的真实等级串、有序 Gale 数据及前缀增量，模型取三因子。输出满足 threeSystem 全部有效行及正支持的实数解，包括固定弱序的严格余量坐标。",
     ["为每个嵌套的掩码对代入 h_C P_e v_D。由实际链的嵌套性，证明未生成的坐标一律为零。矩阵核、外列、径向和含对角应力列分别展开；每次稀疏归并保持行的实数取值。",
      "按固定等级串核对互补三角形的多重集和等长邻边平衡行。接触、平面及 Gram 二次型乘以非负因子。严格递增的相邻割线斜率给出两真前缀的交叉乘积比较。",
      "在 strong 分支用 validModel 的固定等级与全活跃链相等，证明每条强化接触和割线行都留有严格余量。对有限余量取正下界并填入尾部坐标；用 Gram 二次型处理可选整数方向。"]),
    ("B05","B","Orders","Orders","OrderCertificate.ReplaySound",("B05","b05"),
     "","N08","整数重放的通用正确性",
     "输入为已审定参数下通过 checkWitness 的见证。输出每条受覆盖弦序的前缀与固定等级合法，以及该模型的实数可行系统无解。",
     ["先证明 replayResidual 的数组更新与所有带符号的稀疏行求和一致。检查等式和不等式编号的分界、索引界和整数权符号。",
      "把核验到的列向量与可行 y 点乘。系数非负且至少一项在活跃前缀上严格正，故结果严格正。按原行重排有限和，等式贡献零，不等式贡献非正。",
      "对 checkClaim 同时证明允许前缀与固定等长匹配。B02 统一交付 14 包固定数据的接受定理，B05 的可靠性论证供汇总数学证明调用。"]),
    ("B06","B","Orders","Coverage","OrderCertificate.CoverageComplete",("B06","b06"),
     "B01 B02","N09 N10","合并证书与全弦序覆盖",
     "输入为 B01 的完备规范表和 B02 对 14 包数据的统一接受定理。输出每个 eligible 弱序均在某份通过检查器的见证里有声明。",
     ["逐个消解各批解码等式，用同一份 coveragePayloads 固定批序。保留同一见证的所有 claim，不按弦序逐条复制见证。",
      "将覆盖关系按规范等级串归约到有限表成员。原始 claims 中的方向用于恢复实际构型，覆盖键采用未翻转的规范串。",
      "证明 15850 项逐项覆盖，再由 B01 的 iff 引出任意 eligible 弱序。漏掉一批或一个键时覆盖断言应当失败。"]),
    ("M-1","M","Main","Main","Main.FiniteIntervalClassification",("M1","m1"),
     "F-1 F-2 F-3 F-4 F-13 F-9 M-3","N10","有限区间完全单调势主定理",
     "输入为物理区间上的完全单调势。输出经 Taylor 展开后四类全空间极小构型的统一分类，含高阶势所有并列最优参数对。",
     ["用 F-9 构造非负 Taylor 展开，并对任一满足条件的展开建立四分支命题。按系数约束截断相应的 HasSum。",
      "常数势求十项和。一次势使用重心恒等式与三角双锥的零重心，建立极小与零重心的等价。用二至六阶的矩下界及至少一个严格正的非仿射系数，得到低阶分支的取等刚性。",
      "高阶分支按 M-3 实例化，沿用所有并列的最优深度对。"]),
    ("M-2","M","Main","Main","Main.PositiveHalfLineClassification",("M2","m2"),
     "F-10 M-3","N10","整个正半轴上的完全单调势推论",
     "对整个正半轴上非常数的完全单调势，推出标准族精确归约和并列最优参数说明。",
     ["将正半轴的光滑与符号条件限制到 (0,4]，在 4 处用内部连续性给右端条件。",
      "由 F-10 得到各正阶系数严格正，至少一个 n≥7 项存在。把该展开送入 M-3。",
      "直接沿用主定理的高阶分类与等号，不建立第二份弦序覆盖。"]),
    ("M-3","M","Main","Main","Main.HighMinimumReduction",("M3","m3"),
     "F-1 F-2 F-4 F-6 F-8 F-13 G-8 B03 B04 B05 B06 B07 B08","N10","高阶势的族外排除与全部极小构型",
     "输入为具有七阶或更高阶正系数的非负展开。输出最优深度对存在、所有最优深度对的边界分类，以及它们与全空间极小构型的精确对应。",
     ["由 F-6 取得全局极小值。反设有族外极小者，用 B03 取得规范等级串，用 B06 选择覆盖见证，再按该见证的方向取实际构型及 Gale 数据。",
      "用级数结构与无对跖条件实例化 B07，按模型调用 B04 或 B08 取得实数解。B05 保证匹配的支持且排除这一实数解，得出全部极小者属于标准族。",
      "由两深度能量公式及族内外比较得出双向结论。用 G-8 的边界定理排除除三角双锥外的边界深度；取全部并列最优解。"]),
]

def write_card(identifier,group,directory,module,statement,solpart,deps,sources,title,math,steps,numeric=None):
    folder=tasks/directory
    folder.mkdir(exist_ok=True)
    module=f"FivePointMonotone.TaskStatements.{module}"
    solution=f"FivePointMonotone/Solutions/{directory}/{solpart[0]}.lean"
    delivery=f"FivePointMonotone.Solutions.{directory}.{solpart[1]}"
    statement=f"FivePointMonotone.{statement}"
    refs="、".join(sources.split())
    dep_text="、".join(deps.split()) or "共享题面公共定义"
    source_path=module.replace(".","/")+".lean"
    path=folder/(identifier+".md")
    lines=[f"# {identifier} {title}","",
      f"- 参考 [自包含形式化说明](../../docs/自包含形式化说明.md) {refs}。",
      f"- 固定题面 [Lean 文件](../../{source_path})，命题 {statement}。",
      f"- 直接依赖 {dep_text}。",
      f"- 交付 {solution} 内的 {delivery}。",
      "", "## 数学输入与输出","",math,"","## 形式化指南",""]
    if identifier in {"B01", "B02", "B05", "B06"}:
        lines.extend(["现有证书的复核入口见[数值实现与复核](../../reference/numerics/README.md)。", ""])
    lines.extend(f"{i}. {s}" for i,s in enumerate(steps,1))
    lines += ["","## 验收","","~~~text",
        f"python scripts/verify_task.py {identifier} --statement"]
    if numeric:
        lines.append(f"python scripts/verify_task.py {identifier} --data")
        lines.append(f"python scripts/verify_task.py {identifier} --data --batch 1")
    lines.extend([f"python scripts/verify_task.py {identifier}","~~~","",
      "首条命令核验已登记题面，最后一条核验提交声明的完整类型和传递公理。"])
    if numeric:
        lines[-1]+=" 数据重放由共享程序执行，正式完成以固定 Lean 命题的证明为准。"
    path.write_text("\n".join(lines)+"\n",encoding="utf-8")
    add(identifier,group,directory,module,statement.removeprefix("FivePointMonotone."),solpart,deps,sources,
        **({"numeric":numeric,"replay":True} if numeric else {}))

for entry in new:
    write_card(*entry)

accepted_file=tasks/"accepted.json"
accepted=json.loads(accepted_file.read_text(encoding="utf-8")) if accepted_file.is_file() else {}
for row in rows:
    if accepted.get(row["id"])==row["delivery"] and (root/row["solution"]).is_file():
        row["status"]="complete"

ids={r["id"] for r in rows}
assert len(ids)==len(rows)
assert all(set(r["deps"])<=ids and r["id"] not in r["deps"] for r in rows)
issue_file=tasks/"issues.json"
issue_numbers=json.loads(issue_file.read_text(encoding="utf-8")) if issue_file.is_file() else {}
claims_file=tasks/"claims.json"
claims=json.loads(claims_file.read_text(encoding="utf-8")) if claims_file.is_file() else {}
assert set(issue_numbers)<=ids
assert set(claims)<=set(issue_numbers)
assert all(type(number) is int and number>0 for number in issue_numbers.values())
assert len(set(issue_numbers.values()))==len(issue_numbers)
for row in rows:
    if row["id"] in issue_numbers:
        number=issue_numbers[row["id"]]
        row["issue"]=number
        row["issueUrl"]=f"https://github.com/Phat-137/Schwartz-5PointEnergyDLC/issues/{number}"
    if row["id"] in claims and row["status"]!="complete":
        claim=claims[row["id"]]
        assert claim["url"].startswith(row["issueUrl"]+"#issuecomment-")
        row["status"]="claimed"
        row["claimedBy"]=claim["login"]
        row["claimUrl"]=claim["url"]
conditional_plan=json.loads((tasks/"conditional-plan.json").read_text(encoding="utf-8"))
conditional_file=tasks/"conditional-accepted.json"
conditional_accepted=json.loads(conditional_file.read_text(encoding="utf-8")) if conditional_file.is_file() else {}
by_id={row["id"]: row for row in rows}
assert set(conditional_plan) <= ids
assert set(conditional_accepted) <= set(conditional_plan)
for key, plan in conditional_plan.items():
    row=by_id[key]
    requires=plan.get("requires", [])
    assert set(requires) <= ids - {key} and len(set(requires))==len(requires)
    for dependency in requires:
        if dependency not in row["deps"]:
            row["deps"].append(dependency)
    section=["", "", "## 独立交付与依赖", "", plan["guide"]]
    if requires:
        delivery=row["delivery"].rsplit(".", 1)[0]+"."+plan.get("name", row["delivery"].rsplit(".",1)[1]+"_conditional")
        row["conditional"]={
            "delivery": delivery,
            "requires": requires,
            "premises": [by_id[d]["statement"] for d in requires],
            "modules": sorted({by_id[d]["module"] for d in requires} | {row["module"]}),
        }
        section += ["", "登记的条件声明与完整类型", "", "~~~lean",
                    delivery+" : "+" → ".join(row["conditional"]["premises"]+[row["statement"]]),
                    "~~~", "", f"条件验收运行 `python scripts/verify_task.py {key} --conditional`。",
                    f"组装完整定理后运行 `python scripts/verify_task.py {key} --closed`。"]
    if key in conditional_accepted:
        assert requires and conditional_accepted[key]==row["conditional"]["delivery"]
        assert (root/row["solution"]).is_file()
        if row["status"]!="complete":
            row["status"]="conditional"
    card=root/row["card"]
    heading="\n\n## 独立交付与依赖\n"
    current=card.read_text(encoding="utf-8-sig").split(heading, 1)[0].rstrip()
    card.write_text(current+"\n".join(section)+"\n", encoding="utf-8")
visited=set()
visiting=set()
deps={t["id"]:t["deps"] for t in rows}
def visit(x):
    if x in visiting:
        raise ValueError("dependency cycle "+x)
    if x in visited:
        return
    visiting.add(x)
    for y in deps[x]:
        visit(y)
    visiting.remove(x)
    visited.add(x)
for x in ids:
    visit(x)
crosswalk={s:[t["id"] for t in rows if s in t["sources"]] for s in sorted(source_ids)}
assert all(crosswalk.values())
assert set().union(*(set(t["sources"]) for t in rows))==source_ids
registry=dict(schemaVersion=1,sourceCount=len(crosswalk),sourceMap=crosswalk,groups=groups,tasks=rows,
              milestones=[dict(id="integer-replay",title="外部精确证书与本地 Lean 原生弦序重放",status="passed")])
(tasks/"registry.json").write_text(json.dumps(registry,ensure_ascii=False,indent=2)+"\n",encoding="utf-8")
guide=["# 众包任务索引","",
       f"自包含说明的 **{len(source_ids)} 个编号证明节**对应 **{len(rows)} 张任务卡**。B02 统一认领，内部沿用 14 个数据重放批次。",
       "", "[自包含形式化说明](docs/自包含形式化说明.md) · [证明节与任务对应](docs/证明节与任务对应.md) · [工作量复核](docs/任务工作量复核.md) · [认领与验收](CONTRIBUTING.md)",
       "", "| 编号 | 任务卡 | 直接依赖 | 认领 |", "| --- | --- | --- | --- |"]
for task in rows:
    claim="已验收" if task["status"]=="complete" else "待开放"
    if "issue" in task:
        link=f"[#{task['issue']}]({task['issueUrl']})"
        claim=f"已验收 · {link}" if task["status"]=="complete" else link
        if "claimedBy" in task:
            claim=f"{link} · [@{task['claimedBy']}]({task['claimUrl']})"
        if task["status"]=="conditional":
            claim=f"条件证明已合并 · {claim}"
    guide.append(f"| {task['id']} | [{task['title']}]({task['card']}) | "
                 f"{', '.join(task['deps']) or '公共定义'} | {claim} |")
(root/"TASKS.md").write_text("\n".join(guide)+"\n",encoding="utf-8")
cross=["# 证明节与任务对应","",f"覆盖 {len(crosswalk)} 个原编号证明节。每个可独立认领的交付见 [任务索引](../TASKS.md)。","",
       "| 原编号 | 任务卡 |","| --- | --- |"]
by={t["id"]:t for t in rows}
for s, assigned in crosswalk.items():
    links="、".join(f"[{x}](../{by[x]['card']})" for x in assigned)
    cross.append(f"| {s} | {links} |")
(root/"docs/证明节与任务对应.md").write_text("\n".join(cross)+"\n",encoding="utf-8")
print(f"{len(rows)} task cards, {len(crosswalk)} proof sections, all direct dependencies acyclic.")


