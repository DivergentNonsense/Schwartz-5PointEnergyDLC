# RZ-1 正指数极小构型的镜面对称

- **参考说明** [自包含形式化说明](../../docs/自包含形式化说明.md) §4.1、R01。
- **固定题面** [TaskStatements/Riesz.lean](../../FivePointMonotone/TaskStatements/Riesz.lean) 中的 `FivePointMonotone.Riesz.MirrorReduction`。
- **直接依赖** G-1（位置矩阵的秩）、G-2（正平衡与应力分解）、G-13（球面驻点方程）。
- **交付入口** 文件 `FivePointMonotone/Solutions/Riesz/RZ1.lean`，声明 `FivePointMonotone.Solutions.Riesz.rz1`。

## 固定命题

~~~lean
def MirrorReduction : Prop :=
  ∀ p : ℝ, 0 < p → ∀ X : Config,
    IsMinimizer (normalizedPotential p) X → HasRieszMirror X
~~~

## 形式化指南

1. 令指数 $p>0$、边的半弦长平方 $d_{ij}=1-x_i\cdot x_j$，将应力除以 $p$，得到边力 $d_{ij}^{-(p+1)}$。把仿射关系两侧的正权分别归一化。由单位球面的严格凸性，每侧至少包含两个非零权点。选取两点侧为 $A_1,A_2$，三点侧为 $B_1,B_2,B_3$，允许一个 $\beta_j=0$。
2. 记 $a=\alpha_1/\alpha_2\ge1$、$R=\max_j(w_{A_1B_j}/w_{A_2B_j})$。用共享边 $A_1A_2$ 证明 $\theta_1/\theta_2\le\max(1,R^{p/(p+1)})$。应力的秩二分解将各跨侧边力比表示为 $\theta_1/\theta_2$ 与 $a$ 的正分母加权平均。取达到有限最大值的 $j$，推出 $R\le a$。
3. 仿射关系分别与 $A_1,A_2$ 取内积得到 $a\le R^{1/(p+1)}\le a^{1/(p+1)}$，因此 $a=1$。交换两点再做比较得到每个跨侧边力比都等于 1。用实幂的严格单调性得到固定点的镜面等式，把两侧仿射关系写成等权中点。
4. Lean 中依次隔离边长和边力正性、带零权的加权平均、有序有限集最大值以及通过两次比较得到的相等。用公共定义中的 Fin 5 置换重标号。三个固定点的编号由 Riesz 题面固定。

[计算公式及公共定义](../../FivePointMonotone/Problem/Riesz.lean)

## 可执行验收

项目根目录运行下列命令。第一条核对固定题面，第二条验收实际交付声明的完整类型和传递公理。

~~~powershell
python scripts/verify_task.py RZ-1 --statement
python scripts/verify_task.py RZ-1
~~~

