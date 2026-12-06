# 数值实现与复核

从工程根目录运行表中所领任务对应的复核命令。Python 参考程序沿用公开前本地交接包的精确复核实现。输入统一读取 `Tasks/Data/` 和 `Tasks/index.json`。弦序候选枚举在临时目录中生成结果，再与仓库的固定候选表逐项比对。

```text
python -m pip install -r reference/numerics/requirements.txt
```

| 任务 | 固定输入 | 参考实现与复核命令 | Lean 交付 |
| --- | --- | --- | --- |
| B01 | [规范弦序表](../../Tasks/Data/order_keys.json) | `python -B reference/numerics/check.py orders`，比较弱序的两种枚举方法及最终规范串 | 完备枚举及去重 |
| B02、B05、B06 | [14 包清单](../../Tasks/index.json) | `python scripts/verify_task.py B02 --data`，附加 `--batch 1` 可独立重放一包 | 依次交付固定数据的接受定理、检查器可靠性、全域覆盖 |
| F-3、F-4、F-11、F-12、F-13 | [Gram 及混合势证书](../../Tasks/Data/) | `python -B reference/numerics/check.py gram`，以轨道系数和复核四份直接 Gram 证书、三阶矩及混合势 | 矩下界、唯一等号、共用证书语义 |
| RZ-6 | [1024 个参数闭格](../../Tasks/Data/riesz_cells.json) | `python -B reference/numerics/check.py riesz`，复核根包围和五个 Bernstein 系数的严格正下界 | 整段临界区间的统一定理 |
| RZ-16 | [端点包围](../../Tasks/Data/riesz_endpoints.json) | `python -B reference/numerics/check.py endpoints`，交叉乘方并核对两端能量差 | 两端的严格符号 |

弦序实现参考 [整数约束行](../../FivePointMonotone/Rows.lean)、[Lean 重放程序](../../FivePointMonotone/Replay.lean)及[内核算术样例](../../Bench/KernelExample.lean)。用现有数据调试重放，最终执行 `python scripts/verify_task.py <任务编号>` 核对定理类型和传递公理。

发布材料采用固定证书、参考源码和基准记录。全量弦序见证以这 14 包为发布数据源。

维护者准备发布包时，可用 `python -B reference/numerics/check.py all` 一次复核全部 Python 参考计算。
