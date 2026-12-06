# RZ-5 临界区间的 Bernstein 比较与取等分类

- **参考说明** [自包含形式化说明](../../docs/自包含形式化说明.md) R14–R15、R18。
- **固定题面** [TaskStatements/Riesz.lean](../../FivePointMonotone/TaskStatements/Riesz.lean) 中的 `FivePointMonotone.Riesz.CriticalComparison`。
- **直接依赖** RZ-3（对角最优支）、RZ-10（固定差方向的曲率下界）、RZ-13（参考能量下界）、RZ-14（参考梯度双侧界）。
- **交付入口** 文件 `FivePointMonotone/Solutions/Riesz/RZ5.lean`，声明 `FivePointMonotone.Solutions.Riesz.rz5`。

## 固定命题

~~~lean
def CriticalComparison : Prop :=
  ∀ p a : ℝ, p ∈ Icc (6 : ℝ) 8 → OptimalDepth p a →
    (∀ i : Fin 5, 0 < criticalGamma p a i) →
    ∀ x y : ℝ, DepthDomain x y →
      let B := bipyramidEnergy p
      let C := squareEnergy p a
      let t := depthDifference x y
      B + (C - B) * (1 - t) ^ 2 + (p ^ 2 / 4000) * t * (1 - t) ^ 2 ≤
        planarEnergy p x y ∧
      (planarEnergy p x y = min B C ↔
        (x = 0 ∧ y = 1 / 2 ∧ B ≤ C) ∨ (x = a ∧ y = a ∧ C ≤ B))
~~~

## 形式化指南

1. 令 $t=4(y-x)^2$。用 RZ-13 选同一 $t$ 的参考点，任意合法点和参考点只有均值不同。对固定差值的可行均值线段使用 $P_{mm}\ge 8p$：先证明二次切线下界，再配方得 $P\ge V-pG^2/16$。
2. 用 $V$ 的端点值、一阶接触和两个 $G_\pm$ 的端点零点，对 R15 分子精确除去 $u(1-u)^2$ 和 $u(1-u)$。用尾系数公式乘回核验次数及每个系数，并将 $C_p$ 通过 RZ-3 写成 `criticalGamma` 中采用的闭式。端点因子按多项式恒等式处理。
3. 证明四次 Bernstein 基恒非负且和为 1，核对由幂系数到 Bernstein 系数的转换。用平方凸性估计 RZ-14 区间内的梯度平方。将给定的五个严格正系数带入，保留题面指定的 $p^2t(1-t)^2/4000$ 余量。
4. 当 $0<t<1$ 时严格高于 $\min(B_p,C_p)$。在 $t=0$ 用 RZ-3 的唯一对角最小点，在 $t=1$ 从深度域判定唯一端点。RZ-6 单项负责验证整个临界段的系数严格正性。

[计算公式及公共定义](../../FivePointMonotone/Problem/Riesz.lean)

## 可执行验收

在项目根目录运行。第一条核对固定题面，第二条核对交付声明的完整类型和传递公理。

~~~powershell
python scripts/verify_task.py RZ-5 --statement
python scripts/verify_task.py RZ-5
~~~
