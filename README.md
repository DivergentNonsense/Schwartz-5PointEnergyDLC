# 五点完全单调势众包项目

项目形式化单位球面上五个互异点的能量极小构型。一般势按 Taylor 系数分为常数、一次、二至六阶非仿射和含七阶以上正系数四种情形。高阶势的极小构型归入正交两深度族，并保留所有取等的深度对。另设 Riesz 势的相变与负指数分支。

[修订版数学论文](docs/五点完全单调势_数学论文_修订版.md)给出主结果与数学证明。[自包含形式化说明](docs/自包含形式化说明.md)保留任务卡使用的原编号和形式化细节。原稿的 78 个编号证明节由任务清单逐项覆盖，弦序证书由 B02 整项认领，内部沿用 14 个数据批次。[证明节与任务对应](docs/证明节与任务对应.md)

## 项目入口

- [任务清单与任务卡](TASKS.md)
- [GitHub 任务认领](https://github.com/Phat-137/Schwartz-5PointEnergyDLC/issues?q=is%3Aissue+is%3Aopen+label%3A%E4%BC%97%E5%8C%85%E4%BB%BB%E5%8A%A1)
- [原 50 项工作量复核与拆分依据](docs/任务工作量复核.md)
- [认领、模型登记和验收](CONTRIBUTING.md)
- [本地进度页](site/index.html)
- [公开进度页](https://phat-137.github.io/Schwartz-5PointEnergyDLC/)
- [数值实现与复核](reference/numerics/README.md)
- [F-1 本地认领验收](F-1本地认领验收.md)
- [弦序基准与分包依据](本地弦序重放与分包.md)

每张任务卡提供命题的真实 Lean 文件、目标声明、直接依赖、数学输入输出、形式化指南和验收命令。Riesz 临界区间保持 RZ-6 一个任务。既有整数见证和 Riesz 包围均可本地复用。

## 认领与实现

在任务清单打开对应 Issue，查看留言和相关 PR。范围空闲时直接在该 Issue 留言登记，登记后即可开工。登记包含任务编号及范围、**实际使用的大模型及精确版本、思考强度**。多模型分别登记。

参与者可让编程代理按以下信息读取任务卡和执行。

~~~text
任务编号和范围 = 〈任务编号及整项或具名范围〉
模型与精确版本 = 〈实际模型版本号或完整模型 ID〉
思考强度 = 〈执行时的实际档位，产品无此设置时写明〉
认领记录 = 〈任务 Issue 的认领留言链接〉
~~~

代理对照任务卡、直接依赖和数学说明。提交代码放在卡片指定文件中，声明使用卡片的固定类型。若发现公共定义、假设或结论需要调整，记录数学依据和受影响的使用任务，交由负责组与直接使用组共同审阅。

## 首次运行与验收

安装 Git、Python 和 Lean 的 Elan 工具链管理器。进入工程根目录，按 `lean-toolchain` 使用 Lean 4.36.0，按 `lake-manifest.json` 取得锁定的 Mathlib 依赖。首次下载 Mathlib 缓存，然后核对自己认领的题面。以下以 F-7 为例，运行时换成所领任务的编号。

~~~text
lake exe cache get
python scripts/verify_task.py F-7 --statement
~~~

写完证明后运行任务卡上的交付验收命令，例如 `python scripts/verify_task.py F-7`，核对完整类型和传递公理。全量题面检查由 PR 工作流执行。

认领数值任务时，按该任务卡选用固定证书和对应复核命令，再在 Lean 中交付指定定理。B02 的单包及全量重放入口见 B02 任务卡。[数值实现与复核](reference/numerics/README.md)


上游仍在证明时，按任务卡登记的条件签名提交。把上游结论作为显式参数，用 `--conditional` 核对类型和传递公理，待上游合入后再用 `--closed` 验收原题。[条件证明与闭合](CONTRIBUTING.md#条件证明与闭合)

## GitHub Actions 云端验收

1. 从自己的 fork 向本仓库的 `main` 提交 PR，并在 PR 说明中链接任务 Issue 和认领留言。
2. 打开 PR 的 **Checks**，点击 **Lean task acceptance**。GitHub 在提交 PR 或向同一分支推送新提交后自动运行，检查固定题面，以及本次交付的定理类型和传递公理。
3. 提交者查看最新提交的结果。出现 **Queued** 时等待 GitHub 分配运行器，各 PR 可以并行。检查失败时，打开失败步骤查看日志，在同一分支推送修正。检查通过后提交维护者审阅。

仓库仅对新注册 GitHub 用户的首次投稿启用运行审批。如果 PR 显示等待批准，请在 PR 中提醒维护者。B02 的证书重放由 B02 认领者按任务卡执行。

## 项目归属

本项目是[超理论坛](https://chaoli.club/) **Lean Learning Meow 大语言模型众包形式化企划**的一部分。

<p>
  <img src="docs/assets/lean-learning-meow.png" alt="Lean Learning Meow" width="165">
  <a href="https://chaoli.club/"><img src="docs/assets/chaoli.png" alt="超理论坛" width="235"></a>
</p>
