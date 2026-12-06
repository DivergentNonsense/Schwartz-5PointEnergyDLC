# RZ-2 正指数存在性与两深度归约

- **参考说明** [自包含形式化说明](../../docs/自包含形式化说明.md) §4.1、R02。
- **固定题面** [TaskStatements/Riesz.lean](../../FivePointMonotone/TaskStatements/Riesz.lean) 中的 `FivePointMonotone.Riesz.PlanarReduction`。
- **直接依赖** F-1（构型及能量恒等式）、RZ-1（镜面对称）、G-2（正平衡）、G-5（居中固定三角形比较）。
- **交付入口** 文件 `FivePointMonotone/Solutions/Riesz/RZ2.lean`，声明 `FivePointMonotone.Solutions.Riesz.rz2`。

## 固定命题

~~~lean
def PlanarReduction : Prop :=
  (∀ p : ℝ, 0 < p → ∀ X : Config, Valid X →
    energy (positivePotential (2 * p)) X =
      Real.rpow 2 (-p) * energy (normalizedPotential p) X) ∧
  (∀ p : ℝ, 0 < p → ∀ a b : ℝ, |a| < 1 → |b| < 1 →
    energy (normalizedPotential p) (depthConfig a b) = planarEnergy p a b) ∧
  (∀ p : ℝ, 0 < p →
    energy (normalizedPotential p) tbp = bipyramidEnergy p) ∧
  (∀ p : ℝ, 0 < p → ∃ X : Config, IsMinimizer (normalizedPotential p) X) ∧
  (∀ p : ℝ, 0 < p → ∀ X : Config,
    IsMinimizer (normalizedPotential p) X → InFamily X)
~~~

## 形式化指南

1. 以三角双锥能量为上界取子水平集。单边能量为正，故在子水平集上每条半弦长平方都有统一的正下界。把这些条件与五个单位球面约束合成紧集，在其上取连续能量的极小值。子水平集外的能量严格高于上界。
2. 利用 RZ-1 的重标号和中点凸组合。对 G-2 的正平衡方程取镜面法向内积，得到两交换点的平衡权相等。代入中点关系后，三个固定点获得严格正且和为 1 的权重。由 G-5 的比较与等号得出所有全局极小构型的两深度表示。
3. 由 $r_{ij}^2=2(1-x_i\cdot x_j)$ 提取正因子 $2^{-p}$。使用 F-1 的两深度能量公式，在开方形 $|a|,|b|<1$ 上按顶点四边、同径两边与交叉四边整理实幂。这个开邻域公式用于 RZ-4、RZ-7 对极小构型沿深度的双侧变分。

[计算公式及公共定义](../../FivePointMonotone/Problem/Riesz.lean)

## 可执行验收

在项目根目录运行。第一条核对固定题面，第二条核对交付声明的完整类型和传递公理。

~~~powershell
python scripts/verify_task.py RZ-2 --statement
python scripts/verify_task.py RZ-2
~~~
