# RZ-4 小指数区间的严格极小比较

- **参考说明** [自包含形式化说明](../../docs/自包含形式化说明.md) R06、R10。
- **固定题面** [TaskStatements/Riesz.lean](../../FivePointMonotone/TaskStatements/Riesz.lean) 中的 `FivePointMonotone.Riesz.SmallExponents`。
- **直接依赖** F-1（有效构型与全等能量）、RZ-2（存在性及开方形公式）、RZ-3（对角最优支）、RZ-10（偏导）、RZ-11（严格差商）。
- **交付入口** 文件 `FivePointMonotone/Solutions/Riesz/RZ4.lean`，声明 `FivePointMonotone.Solutions.Riesz.rz4`。

## 固定命题

~~~lean
def SmallExponents : Prop :=
  ∀ p x y : ℝ, 0 < p → p ≤ 6 → DepthDomain x y →
    bipyramidEnergy p ≤ planarEnergy p x y ∧
      (planarEnergy p x y = bipyramidEnergy p ↔ x = 0 ∧ y = 1 / 2)
~~~

## 形式化指南

1. 用 RZ-2 取得一个全空间极小构型并重标为闭三角形中的深度对。F-1 和 RZ-2 的开方形公式允许独立变化两个深度，因此深度对在该方形中满足两个驻点等式，包括落在三角形边界的情形。
2. 用 $P_x=0$ 的严格递减曲线定位不等纬深驻点，得到 $x<a(p)<y$。建立 R06 的归一化偏导差恒等式。使用 RZ-11 及 $x<1/4,y>3/20$ 得到严格正号，排除不等纬深内点。
3. 对角驻点只能是最优深度处。沿 $(a-h,a+h)$ 取差恒等式的极限得到负二阶导，重节点差商按 RZ-11 的导数定义处理。$x=0$ 或 $y=1/2$ 的驻点由两偏导公式锁定为 $(0,1/2)$。
4. 将全局极小点的能量值传回任一合法深度对。若另一个深度对取等，其构型也取得全空间极小值，再用相同的驻点分类确定深度。

[计算公式及公共定义](../../FivePointMonotone/Problem/Riesz.lean)

## 可执行验收

在项目根目录运行。第一条核对固定题面，第二条核对交付声明的完整类型和传递公理。

~~~powershell
python scripts/verify_task.py RZ-4 --statement
python scripts/verify_task.py RZ-4
~~~
