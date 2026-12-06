# 本地进度页

从项目根目录运行 **python site/build_progress.py**，然后在浏览器打开 **site/index.html**。进度页可直接读取生成的快照。也可在项目根目录运行 **python -m http.server 8000 --bind 127.0.0.1**，打开本地的 site 路径。

任务列表和状态取自 Tasks/registry.json。贡献列表读取 site/contributors.json。首次发布将 GitHub 主持人 Phat-137 提交且实际保留的 Lean 源码计入主持人。每条记录使用 login、leanLines，并可附 profileUrl、avatarUrl 和 isHost。题面、条件证明和通过验收的 Lean 定理各有对应状态。更新这些来源后重新生成快照。

标准与复古主题沿用上一项目的本地页面风格，交互构型使用一个两深度球体，提供三角双锥和正方锥锁定。数字图案沿用上一项目采用的 Richard Evan Schwartz《1–100 Factored》插图。字体许可随相应字体文件提供。

