# RZ-6 临界区间五个 Bernstein 系数的统一认证

- **参考说明** [自包含形式化说明](../../docs/自包含形式化说明.md) R16–R17。
- **固定题面** [TaskStatements/Riesz.lean](../../FivePointMonotone/TaskStatements/Riesz.lean) 中的 `FivePointMonotone.Riesz.CriticalBernsteinPositive`。
- **直接依赖** 固定的 OptimalDepth 与 criticalGamma 数学表达式。已验证的本地数值交接包。
- **交付入口** 文件 `FivePointMonotone/Solutions/Riesz/RZ6.lean`，声明 `FivePointMonotone.Solutions.Riesz.rz6`。

## 固定命题

~~~lean
def CriticalBernsteinPositive : Prop :=
  ∀ p a : ℝ, p ∈ Icc (6 : ℝ) 8 → OptimalDepth p a →
    ∀ i : Fin 5, 0 < criticalGamma p a i
~~~

## 形式化指南

现有证书的复核入口见[数值实现与复核](../../reference/numerics/README.md)。

1. 使用交接包中已通过精确复核的 [1024 个参数闭格](../Data/riesz_cells.json)、根端点数据和外向定点算术。分别校验方锥方程在两个根端点的严格异号。结合对 $a$ 的严格单调性，得到整个参数盒的根包围。
2. 对实幂、对数、指数复用固定的级数尾项界。按 Lean 中的幂 jet 递推、重复节点 Hermite 表、偶项对称和、已知零因子系数及 Bernstein 变换传播区间。全过程核对分母的符号以及每一步的外向取整。
3. 用同一 checker 重放所有格。闭格覆盖 $[6,8]$，对每格输出五个严格正的有理下界，再用正确性定理导出实数结果。原生重放用于测时和排查数据错误，交付声明仍按可信题面核验。
4. 该项作为一个完整任务认领。可在本地分批调试，共用输入数据与同一数学输出。真实证书已随本地数值交接包提供，可按原记录核对，算术范围以已验证的格为准。

[计算公式及公共定义](../../FivePointMonotone/Problem/Riesz.lean)

## 可执行验收

项目根目录运行下列命令。第一条核对固定题面，第二条验收实际交付声明的完整类型和传递公理。

~~~powershell
python scripts/verify_task.py RZ-6 --statement
python scripts/verify_task.py RZ-6
~~~

