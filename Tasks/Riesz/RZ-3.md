# RZ-3 最优对角纬深与最优能量导数

- **参考说明** [自包含形式化说明](../../docs/自包含形式化说明.md) R04–R05。
- **固定题面** [TaskStatements/Riesz.lean](../../FivePointMonotone/TaskStatements/Riesz.lean) 中的 `FivePointMonotone.Riesz.OptimalDiagonal`。
- **直接依赖** RZ-10（深度微分和曲率）。
- **交付入口** 文件 `FivePointMonotone/Solutions/Riesz/RZ3.lean`，声明 `FivePointMonotone.Solutions.Riesz.rz3`。

## 固定命题

~~~lean
def OptimalDiagonal : Prop :=
  ∃ a : ℝ → ℝ, ContinuousOn a (Ioi 0) ∧
    DifferentiableOn ℝ a (Ioi 0) ∧ StrictMonoOn (fun p => p * a p) (Ioi 0) ∧
    ∀ p : ℝ, 0 < p →
      OptimalDepth p (a p) ∧ (∀ b, OptimalDepth p b → b = a p) ∧
      (p ≤ 6 → 3 / 20 < a p) ∧
      squareEnergy p (a p) = 2 * Real.rpow (1 + a p) (1 - p) / a p ∧
      (∀ x ∈ Icc (0 : ℝ) (1 / 2),
        squareEnergy p (a p) ≤ squareEnergy p x ∧
        (squareEnergy p x = squareEnergy p (a p) ↔ x = a p)) ∧
      (-deriv (fun q => Real.log (squareEnergy q (a q))) p =
        ((1 + a p) * Real.log (1 + a p) + (1 - a p) * Real.log (1 - a p)) /
          (1 + a p) +
        (1 - a p) / (1 + a p) * Real.rpow 2 (-p) /
          (2 + Real.rpow 2 (-p)) * Real.log 2)
~~~

## 形式化指南

1. 在对角线上提取正因子，导数符号由 $(2+2^{-p})x-(1-x)^{p+1}$ 决定。核对 $x=0$ 与 $x=1/4$ 的严格异号，后者来自 $t\mapsto t^{p+1}$ 的严格 Jensen 不等式。单调性给唯一根及全部对角等号。用根方程消去最优能量中的 $(1-a)^{-p}$。
2. 在 $0<p\le6$，以 $x=3/20$ 代入根方程。对 $q=p+1$ 的两端使用有理幂比较，再用 $q\mapsto\log((17/20)^q/(2+2^{1-q}))$ 的凹性传播下界。
3. 对根残量核对关于 $a$ 的偏导严格小于 $-2$。在正指数开区间用隐函数定理构造局部连续可微根，由唯一性拼成同一个函数。令 $d=pa(p)$ 固定，比较 $(1-d/p)^{p+1}$ 和 $(2+2^{-p})d/p$ 的单调性，或直接使用根的导数界，得到 $pa(p)$ 严格增。
4. 最优点处深度方向导数为零。对 $C_p=P_p(a(p),a(p))$ 应用链式法则，结合根方程整理 $-C_p'/C_p$，再用 $C_p>0$ 写成对数导数。

[计算公式及公共定义](../../FivePointMonotone/Problem/Riesz.lean)

## 可执行验收

在项目根目录运行。第一条核对固定题面，第二条核对交付声明的完整类型和传递公理。

~~~powershell
python scripts/verify_task.py RZ-3 --statement
python scripts/verify_task.py RZ-3
~~~
