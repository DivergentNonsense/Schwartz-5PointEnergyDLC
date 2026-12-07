# RZ-9 负指数势的积分表示与严格极小性

- **参考说明** [自包含形式化说明](../../docs/自包含形式化说明.md) R30、R31。
- **固定题面** [TaskStatements/Riesz.lean](../../FivePointMonotone/TaskStatements/Riesz.lean) 中的 `FivePointMonotone.Riesz.NegativePhaseTransition`。
- **直接依赖** F-1（有效构型与全等能量）、RZ-17（有理核唯一极小）。
- **交付入口** 文件 `FivePointMonotone/Solutions/Riesz/RZ9.lean`，声明 `FivePointMonotone.Solutions.Riesz.rz9`。

## 固定命题

~~~lean
def NegativePhaseTransition : Prop :=
  ∀ s : ℝ, -2 < s → s < 0 → ∀ X : Config,
    IsMinimizer (negativePotential s) X ↔ Valid X ∧ Congruent X tbp
~~~

## 形式化指南

1. 令 $q=2+2t$、$\alpha=-s/2\in(0,1)$。把 $4^\alpha-(4-q)^\alpha$ 写为 $v^\alpha[(4+v-q)^{-1}-(4+v)^{-1}]$ 在正半轴上的积分乘正常数。先证明靠近零及无穷的可积支配界，再在 $q\le q_0<4$ 上交换求导与积分。
2. 将求导结果用 $v=(4-q)w$ 缩放，得到正的归一化常数和 $\alpha(4-q)^{\alpha-1}$，在 $q=0$ 比较初值得到积分恒等式。对每个点对都有 $q<4$，可取统一 $q_0$。
3. 交换十条边的有限和与积分。由 RZ-17，非三角双锥全等类的有理核总能量差对每个 $v>0$ 严格正。利用正权和积分的严格性导出能量的严格比较。最后应用 $4-q=r^2$，构型无关的常数抵消。

[计算公式及公共定义](../../FivePointMonotone/Problem/Riesz.lean)

## 可执行验收

在项目根目录运行。第一条核对固定题面，第二条核对交付声明的完整类型和传递公理。

~~~powershell
python scripts/verify_task.py RZ-9 --statement
python scripts/verify_task.py RZ-9
~~~

## 独立交付与依赖

把有理核唯一极小性作为显式前提。积分表示、能量比较与严格性留在 RZ-9；将 RZ-17 的实际定理代入后再登记负指数分支闭合。

登记的条件声明与完整类型

~~~lean
FivePointMonotone.Solutions.Riesz.rz9_of : FivePointMonotone.Riesz.RationalKernelMinimum → FivePointMonotone.Riesz.NegativePhaseTransition
~~~

条件验收运行 `python scripts/verify_task.py RZ-9 --conditional`。
组装完整定理后运行 `python scripts/verify_task.py RZ-9 --closed`。
