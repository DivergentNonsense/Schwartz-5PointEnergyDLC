# RZ-8 正指数相变与临界点并列构型

- **参考说明** [自包含形式化说明](../../docs/自包含形式化说明.md) R26、R28、R31。
- **固定题面** [TaskStatements/Riesz.lean](../../FivePointMonotone/TaskStatements/Riesz.lean) 中的 `FivePointMonotone.Riesz.PositivePhaseTransition`。
- **直接依赖** F-1（构型及全等能量）、RZ-2（两深度归约）、RZ-3（最优能量导数）、RZ-4、RZ-5、RZ-6、RZ-7（三段比较及临界证书）、RZ-16（夹住相变点的两端符号）。
- **交付入口** 文件 `FivePointMonotone/Solutions/Riesz/RZ8.lean`，声明 `FivePointMonotone.Solutions.Riesz.rz8`。

## 固定命题

~~~lean
def PositivePhaseTransition : Prop :=
  ∃! s₀ : ℝ, s₀ ∈ Ioo (15 + 1 / 21 : ℝ) (15 + 2 / 41) ∧ PositivePhaseAt s₀
~~~

## 形式化指南

1. 从最优能量导数计算 $C_p/B_p$ 的导数。由 $pa(p)>9/10$ 和 $a(p)<1/4$ 给出 R26 的下界，用固定有理比较和对数的积分界，证明在 $p\ge6$ 比值严格降。
2. 由 RZ-16 的两端符号和介值定理得到唯一交叉。把 $p_*$ 转回 $s_*=2p_*$ 并核对区间端点。按 $p\le 6$、$6<p<8$、$p\ge8$ 应用各段比较，保留两个端点构型的全部等号。
3. 利用 RZ-2 拉回全部有效五点构型，提取正的归一化系数以保持最小性。用对跖点对的存在区分三角双锥与方锥的全等类。任意满足相变题面的指数对应两个构型同时极小，因此是能量比的交叉点。

[计算公式及公共定义](../../FivePointMonotone/Problem/Riesz.lean)

## 可执行验收

在项目根目录运行。第一条核对固定题面，第二条核对交付声明的完整类型和传递公理。

~~~powershell
python scripts/verify_task.py RZ-8 --statement
python scripts/verify_task.py RZ-8
~~~

## 独立交付与依赖

用已合入主线的 RZ-2、RZ-4、RZ-5、RZ-6、RZ-7、RZ-16 闭合正指数相变。同步主分支后，交付范围收敛到 RZ-8 的拼接和临界共存。
