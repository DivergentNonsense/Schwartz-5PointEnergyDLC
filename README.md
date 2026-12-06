# 五点完全单调势众包项目

项目形式化单位球面上五个互异点的能量极小构型。一般势按 Taylor 系数分为常数、一次、二至六阶非仿射和含七阶以上正系数四种情形。高阶势的极小构型归入正交两深度族，并保留所有取等的深度对。另设 Riesz 势的相变与负指数分支。

[修订版数学论文](docs/五点完全单调势_数学论文_修订版.md)给出主结果与数学证明。[自包含形式化说明](docs/自包含形式化说明.md)保留任务卡使用的原编号和形式化细节。原稿的 78 个编号证明节由任务清单逐项覆盖，弦序证书由 B02 整项认领，内部沿用 14 个数据批次。[证明节与任务对应](docs/证明节与任务对应.md)

## 本地入口

- [任务清单与任务卡](TASKS.md)
- [原 50 项工作量复核与拆分依据](docs/任务工作量复核.md)
- [认领、模型登记和验收](CONTRIBUTING.md)
- [本地进度页](site/index.html)
- [公开进度页](https://phat-137.github.io/Schwartz-5PointEnergyDLC/)
- [数值实现与复核](reference/numerics/README.md)
- [F-1 本地认领验收](F-1本地认领验收.md)
- [弦序基准与分包依据](本地弦序重放与分包.md)

每张任务卡提供命题的真实 Lean 文件、目标声明、直接依赖、数学输入输出、形式化指南和验收命令。Riesz 临界区间保持 RZ-6 一个任务。既有整数见证和 Riesz 包围均可本地复用。

## 认领与实现

启用线上协作后，由参与者查同范围的 Issue 和 PR，在原任务 Issue 登记，登记成功即可开工。登记包含任务编号及范围、**实际使用的大模型及精确版本、思考强度**。多模型分别登记。当前可在本地预览登记与验收流程。

参与者可让编程代理按以下信息读取任务卡和执行。

~~~text
任务编号和范围 = 〈任务编号及整项或具名范围〉
模型与精确版本 = 〈实际模型版本号或完整模型 ID〉
思考强度 = 〈执行时的实际档位，产品无此设置时写明〉
认领记录 = 〈启用线上协作后填正式登记链接〉
~~~

代理对照任务卡、直接依赖和数学说明。提交代码放在卡片指定文件中，声明使用卡片的固定类型。若发现公共定义、假设或结论需要调整，记录数学依据和受影响的使用任务，交由负责组与直接使用组共同审阅。

## 首次运行与验收

安装 Git、Python 和 Lean 的 Elan 工具链管理器。进入工程根目录，按 `lean-toolchain` 使用 Lean 4.36.0，按 `lake-manifest.json` 取得锁定的 Mathlib 依赖。首次运行先下载 Mathlib 缓存，再核验一份实际题面。

~~~text
lake exe cache get
python scripts/verify_task.py F-1 --show
python scripts/verify_task.py F-1 --statement
python scripts/verify_task.py --all-statements
python scripts/verify_task.py B02 --data --batch 1
python scripts/verify_task.py B02 --data
python site/build_progress.py
~~~

正式验收使用 Lean 4.36.0 及固定 Mathlib 依赖。--statement 构建并核对题面，交付后用无选项命令比较完整类型与传递公理。B02 的 --data 重放全部包，可用 --batch 指定一包。进度页分别统计题面、条件证明和正式闭合。本地准备阶段使用文件浏览器打开 site/index.html。

外部数值参考程序使用 Python 3.13。请在 Python 虚拟环境中安装依赖并运行复核。

~~~text
python -m pip install -r reference/numerics/requirements.txt
python -B reference/numerics/check.py all
~~~

众包发布包的复算命令见上述入口及数值索引。论文附录 D.4 记载研究阶段的附件与复算方法。数值任务复用固定证书。先按数值索引运行相应的数据复核，再在 Lean 中交付任务卡指定的定理。Python 复核依赖只供数值参考程序使用。

