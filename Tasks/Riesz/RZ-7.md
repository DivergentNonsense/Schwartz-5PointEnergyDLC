# RZ-7 大指数的剩余区域下界与极小分类

- **参考说明** [自包含形式化说明](../../docs/自包含形式化说明.md) R22–R25。
- **固定题面** [TaskStatements/Riesz.lean](../../FivePointMonotone/TaskStatements/Riesz.lean) 中的 `FivePointMonotone.Riesz.LargeExponents`。
- **直接依赖** F-1（有效构型与全等能量）、RZ-2（存在性及开方形公式）、RZ-3（对角支与最优能量导数）、RZ-10（偏导）、RZ-15（窄条排除）。
- **交付入口** 文件 `FivePointMonotone/Solutions/Riesz/RZ7.lean`，声明 `FivePointMonotone.Solutions.Riesz.rz7`。

## 固定命题

~~~lean
def LargeExponents : Prop :=
  ∀ p a x y : ℝ, 8 ≤ p → OptimalDepth p a → DepthDomain x y →
    squareEnergy p a ≤ planarEnergy p x y ∧
      (planarEnergy p x y = squareEnergy p a ↔ x = a ∧ y = a)
~~~

## 形式化指南

1. 对全空间极小点用开方形深度公式得到驻点等式，从 RZ-15 取得 $z>2/9$ 和参考直线的深度界 $x<W_0$。用 $(1-z)^{-p}$ 对 $z$ 的差商单调性及其关于 $p$ 的差商单调性，把 $px$ 压到 $8/29$ 以下。
2. 以 $u=px,v=1/2-y$ 建立显式二次下界。分别对 $(1+x)^{-p}$、$(1-xy)^{-p}$ 用指数下界及 Taylor 余项。建立 R23 对固定 $y$ 的能量差随 $p$ 增的比较，用对数导数的有理上下界归约到 $p=8$。
3. 在 $p=8$ 核对 $x_*=3/7$ 处二阶导切线与试探纬深 $2/15$ 的能量差。对二次式配方，获得 R24 的统一正余量。边界三角双锥通过 $y=1/2$ 的同一能量差排除。
4. 全空间极小点只剩对角最优深度。由任意合法两深度构型的有效性把全局最优值传回题面，并用驻点分类证明等号唯一。

[计算公式及公共定义](../../FivePointMonotone/Problem/Riesz.lean)

## 可执行验收

在项目根目录运行。第一条核对固定题面，第二条核对交付声明的完整类型和传递公理。

~~~powershell
python scripts/verify_task.py RZ-7 --statement
python scripts/verify_task.py RZ-7
~~~
