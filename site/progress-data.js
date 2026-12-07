window.MONOTONE_PROGRESS = {
  "stamp": "2026-12-07T09:25+08:00",
  "groups": [
    {
      "id": "F",
      "title": "公共基础"
    },
    {
      "id": "RZ",
      "title": "Riesz 势"
    },
    {
      "id": "G",
      "title": "几何归约"
    },
    {
      "id": "B",
      "title": "弦序认证"
    },
    {
      "id": "M",
      "title": "主定理"
    }
  ],
  "tasks": [
    {
      "id": "F-1",
      "title": "公共构型、十条弦与两深度能量",
      "group": "F",
      "statement": "FivePointMonotone.Foundation.CoreIdentities",
      "module": "FivePointMonotone.TaskStatements.Foundation",
      "card": "Tasks/Foundation/F-1.md",
      "deps": [],
      "status": "complete"
    },
    {
      "id": "F-2",
      "title": "非负幂级数的严格性与逐矩能量比较",
      "group": "F",
      "statement": "FivePointMonotone.Foundation.TaylorAndComparison",
      "module": "FivePointMonotone.TaskStatements.Foundation",
      "card": "Tasks/Foundation/F-2.md",
      "deps": [
        "F-1"
      ],
      "status": "complete",
      "issue": 1,
      "issueUrl": "https://github.com/Phat-137/Schwartz-5PointEnergyDLC/issues/1"
    },
    {
      "id": "F-3",
      "title": "二至四阶矩的锐下界",
      "group": "F",
      "statement": "FivePointMonotone.Foundation.LowMomentBounds",
      "module": "FivePointMonotone.TaskStatements.Foundation",
      "card": "Tasks/Foundation/F-3.md",
      "deps": [
        "F-11"
      ],
      "status": "claimed",
      "issue": 2,
      "issueUrl": "https://github.com/Phat-137/Schwartz-5PointEnergyDLC/issues/2",
      "claimedBy": "DivergentNonsense",
      "claimUrl": "https://github.com/Phat-137/Schwartz-5PointEnergyDLC/issues/2#issuecomment-7462077927"
    },
    {
      "id": "F-4",
      "title": "五阶矩的锐下界",
      "group": "F",
      "statement": "FivePointMonotone.Foundation.FifthMomentBound",
      "module": "FivePointMonotone.TaskStatements.Foundation",
      "card": "Tasks/Foundation/F-4.md",
      "deps": [
        "F-11"
      ],
      "status": "complete",
      "issue": 3,
      "issueUrl": "https://github.com/Phat-137/Schwartz-5PointEnergyDLC/issues/3"
    },
    {
      "id": "F-5",
      "title": "逐矩接触界",
      "group": "F",
      "statement": "FivePointMonotone.Foundation.ContactBounds",
      "module": "FivePointMonotone.TaskStatements.Foundation",
      "card": "Tasks/Foundation/F-5.md",
      "deps": [
        "F-1",
        "F-2",
        "F-3"
      ],
      "status": "complete",
      "issue": 4,
      "issueUrl": "https://github.com/Phat-137/Schwartz-5PointEnergyDLC/issues/4"
    },
    {
      "id": "F-6",
      "title": "标准族、镜面类与全空间的极小值取得",
      "group": "F",
      "statement": "FivePointMonotone.Foundation.MinimumAttainment",
      "module": "FivePointMonotone.TaskStatements.Foundation",
      "card": "Tasks/Foundation/F-6.md",
      "deps": [
        "F-1",
        "F-2",
        "F-5"
      ],
      "status": "complete",
      "issue": 5,
      "issueUrl": "https://github.com/Phat-137/Schwartz-5PointEnergyDLC/issues/5"
    },
    {
      "id": "F-7",
      "title": "Gram 矩阵与全等",
      "group": "F",
      "statement": "FivePointMonotone.Foundation.GramCongruence",
      "module": "FivePointMonotone.TaskStatements.Foundation",
      "card": "Tasks/Foundation/F-7.md",
      "deps": [],
      "status": "complete",
      "issue": 6,
      "issueUrl": "https://github.com/Phat-137/Schwartz-5PointEnergyDLC/issues/6"
    },
    {
      "id": "F-8",
      "title": "对跖构型的锐能量比较",
      "group": "F",
      "statement": "FivePointMonotone.Foundation.AntipodalMinimum",
      "module": "FivePointMonotone.TaskStatements.Foundation",
      "card": "Tasks/Foundation/F-8.md",
      "deps": [
        "F-1",
        "F-7"
      ],
      "status": "complete",
      "issue": 7,
      "issueUrl": "https://github.com/Phat-137/Schwartz-5PointEnergyDLC/issues/7"
    },
    {
      "id": "F-9",
      "title": "绝对单调函数的 Taylor 展开",
      "group": "F",
      "statement": "FivePointMonotone.Foundation.FiniteTaylorExpansion",
      "module": "FivePointMonotone.TaskStatements.Foundation",
      "card": "Tasks/Foundation/F-9.md",
      "deps": [],
      "status": "complete",
      "issue": 8,
      "issueUrl": "https://github.com/Phat-137/Schwartz-5PointEnergyDLC/issues/8"
    },
    {
      "id": "F-10",
      "title": "正半轴完全单调势的严格 Taylor 系数",
      "group": "F",
      "statement": "FivePointMonotone.Foundation.HalflineStrictTaylor",
      "module": "FivePointMonotone.TaskStatements.Foundation",
      "card": "Tasks/Foundation/F-10.md",
      "deps": [
        "F-9"
      ],
      "status": "complete",
      "issue": 9,
      "issueUrl": "https://github.com/Phat-137/Schwartz-5PointEnergyDLC/issues/9"
    },
    {
      "id": "F-11",
      "title": "Gram 平方和证书的正确性与唯一等号",
      "group": "F",
      "statement": "FivePointMonotone.Foundation.GramSOSSoundness",
      "module": "FivePointMonotone.TaskStatements.Foundation",
      "card": "Tasks/Foundation/F-11.md",
      "deps": [
        "F-1",
        "F-7"
      ],
      "status": "complete",
      "issue": 10,
      "issueUrl": "https://github.com/Phat-137/Schwartz-5PointEnergyDLC/issues/10"
    },
    {
      "id": "F-12",
      "title": "负 Riesz 专用混合四次势",
      "group": "F",
      "statement": "FivePointMonotone.Foundation.MixedKernelBound",
      "module": "FivePointMonotone.TaskStatements.Foundation",
      "card": "Tasks/Foundation/F-12.md",
      "deps": [
        "F-11"
      ],
      "status": "complete",
      "issue": 11,
      "issueUrl": "https://github.com/Phat-137/Schwartz-5PointEnergyDLC/issues/11"
    },
    {
      "id": "F-13",
      "title": "六阶矩的锐下界",
      "group": "F",
      "statement": "FivePointMonotone.Foundation.SixthMomentBound",
      "module": "FivePointMonotone.TaskStatements.Foundation",
      "card": "Tasks/Foundation/F-13.md",
      "deps": [
        "F-11"
      ],
      "status": "claimed",
      "issue": 12,
      "issueUrl": "https://github.com/Phat-137/Schwartz-5PointEnergyDLC/issues/12",
      "claimedBy": "DivergentNonsense",
      "claimUrl": "https://github.com/Phat-137/Schwartz-5PointEnergyDLC/issues/12#issuecomment-7462098538"
    },
    {
      "id": "F-14",
      "title": "大圆上的五点接触界",
      "group": "F",
      "statement": "FivePointMonotone.Foundation.GreatCircleContact",
      "module": "FivePointMonotone.TaskStatements.Foundation",
      "card": "Tasks/Foundation/F-14.md",
      "deps": [
        "F-1"
      ],
      "status": "complete",
      "issue": 13,
      "issueUrl": "https://github.com/Phat-137/Schwartz-5PointEnergyDLC/issues/13"
    },
    {
      "id": "RZ-1",
      "title": "正指数极小构型的镜面对称",
      "group": "RZ",
      "statement": "FivePointMonotone.Riesz.MirrorReduction",
      "module": "FivePointMonotone.TaskStatements.Riesz",
      "card": "Tasks/Riesz/RZ-1.md",
      "deps": [
        "G-1",
        "G-2",
        "G-13"
      ],
      "status": "claimed",
      "issue": 14,
      "issueUrl": "https://github.com/Phat-137/Schwartz-5PointEnergyDLC/issues/14",
      "claimedBy": "dtq1997",
      "claimUrl": "https://github.com/Phat-137/Schwartz-5PointEnergyDLC/issues/14#issuecomment-7462274645"
    },
    {
      "id": "RZ-2",
      "title": "正指数存在性与两深度归约",
      "group": "RZ",
      "statement": "FivePointMonotone.Riesz.PlanarReduction",
      "module": "FivePointMonotone.TaskStatements.Riesz",
      "card": "Tasks/Riesz/RZ-2.md",
      "deps": [
        "F-1",
        "RZ-1",
        "G-2",
        "G-5"
      ],
      "status": "claimed",
      "issue": 15,
      "issueUrl": "https://github.com/Phat-137/Schwartz-5PointEnergyDLC/issues/15",
      "claimedBy": "dtq1997",
      "claimUrl": "https://github.com/Phat-137/Schwartz-5PointEnergyDLC/issues/15#issuecomment-7463583043"
    },
    {
      "id": "RZ-3",
      "title": "最优对角纬深与最优能量导数",
      "group": "RZ",
      "statement": "FivePointMonotone.Riesz.OptimalDiagonal",
      "module": "FivePointMonotone.TaskStatements.Riesz",
      "card": "Tasks/Riesz/RZ-3.md",
      "deps": [
        "RZ-10"
      ],
      "status": "complete",
      "issue": 16,
      "issueUrl": "https://github.com/Phat-137/Schwartz-5PointEnergyDLC/issues/16"
    },
    {
      "id": "RZ-4",
      "title": "小指数区间的严格极小比较",
      "group": "RZ",
      "statement": "FivePointMonotone.Riesz.SmallExponents",
      "module": "FivePointMonotone.TaskStatements.Riesz",
      "card": "Tasks/Riesz/RZ-4.md",
      "deps": [
        "F-1",
        "RZ-2",
        "RZ-3",
        "RZ-10",
        "RZ-11"
      ],
      "status": "claimed",
      "issue": 17,
      "issueUrl": "https://github.com/Phat-137/Schwartz-5PointEnergyDLC/issues/17",
      "claimedBy": "dtq1997",
      "claimUrl": "https://github.com/Phat-137/Schwartz-5PointEnergyDLC/issues/17#issuecomment-7462740529"
    },
    {
      "id": "RZ-5",
      "title": "临界区间的 Bernstein 比较与取等分类",
      "group": "RZ",
      "statement": "FivePointMonotone.Riesz.CriticalComparison",
      "module": "FivePointMonotone.TaskStatements.Riesz",
      "card": "Tasks/Riesz/RZ-5.md",
      "deps": [
        "RZ-3",
        "RZ-10",
        "RZ-13",
        "RZ-14"
      ],
      "status": "claimed",
      "issue": 18,
      "issueUrl": "https://github.com/Phat-137/Schwartz-5PointEnergyDLC/issues/18",
      "claimedBy": "dtq1997",
      "claimUrl": "https://github.com/Phat-137/Schwartz-5PointEnergyDLC/issues/18#issuecomment-7463113911"
    },
    {
      "id": "RZ-6",
      "title": "临界区间五个 Bernstein 系数的统一认证",
      "group": "RZ",
      "statement": "FivePointMonotone.Riesz.CriticalBernsteinPositive",
      "module": "FivePointMonotone.TaskStatements.Riesz",
      "card": "Tasks/Riesz/RZ-6.md",
      "deps": [],
      "status": "complete",
      "issue": 19,
      "issueUrl": "https://github.com/Phat-137/Schwartz-5PointEnergyDLC/issues/19"
    },
    {
      "id": "RZ-7",
      "title": "大指数的剩余区域下界与极小分类",
      "group": "RZ",
      "statement": "FivePointMonotone.Riesz.LargeExponents",
      "module": "FivePointMonotone.TaskStatements.Riesz",
      "card": "Tasks/Riesz/RZ-7.md",
      "deps": [
        "F-1",
        "RZ-2",
        "RZ-3",
        "RZ-10",
        "RZ-15"
      ],
      "status": "claimed",
      "issue": 20,
      "issueUrl": "https://github.com/Phat-137/Schwartz-5PointEnergyDLC/issues/20",
      "claimedBy": "dtq1997",
      "claimUrl": "https://github.com/Phat-137/Schwartz-5PointEnergyDLC/issues/20#issuecomment-7463263587"
    },
    {
      "id": "RZ-8",
      "title": "正指数相变与临界点并列构型",
      "group": "RZ",
      "statement": "FivePointMonotone.Riesz.PositivePhaseTransition",
      "module": "FivePointMonotone.TaskStatements.Riesz",
      "card": "Tasks/Riesz/RZ-8.md",
      "deps": [
        "F-1",
        "RZ-2",
        "RZ-3",
        "RZ-4",
        "RZ-5",
        "RZ-6",
        "RZ-7",
        "RZ-16"
      ],
      "status": "claimed",
      "issue": 21,
      "issueUrl": "https://github.com/Phat-137/Schwartz-5PointEnergyDLC/issues/21",
      "claimedBy": "dtq1997",
      "claimUrl": "https://github.com/Phat-137/Schwartz-5PointEnergyDLC/issues/21#issuecomment-7464328858"
    },
    {
      "id": "RZ-9",
      "title": "负指数势的积分表示与严格极小性",
      "group": "RZ",
      "statement": "FivePointMonotone.Riesz.NegativePhaseTransition",
      "module": "FivePointMonotone.TaskStatements.Riesz",
      "card": "Tasks/Riesz/RZ-9.md",
      "deps": [
        "F-1",
        "RZ-17"
      ],
      "status": "claimed",
      "issue": 22,
      "issueUrl": "https://github.com/Phat-137/Schwartz-5PointEnergyDLC/issues/22",
      "claimedBy": "Fenyutanchan",
      "claimUrl": "https://github.com/Phat-137/Schwartz-5PointEnergyDLC/issues/22#issuecomment-7463968057"
    },
    {
      "id": "RZ-10",
      "title": "两深度能量的偏导与固定差值的强凸性",
      "group": "RZ",
      "statement": "FivePointMonotone.Riesz.DepthDifferentialBounds",
      "module": "FivePointMonotone.TaskStatements.Riesz",
      "card": "Tasks/Riesz/RZ-10.md",
      "deps": [],
      "status": "complete",
      "issue": 23,
      "issueUrl": "https://github.com/Phat-137/Schwartz-5PointEnergyDLC/issues/23"
    },
    {
      "id": "RZ-11",
      "title": "小指数差商的曲率估计与严格比较",
      "group": "RZ",
      "statement": "FivePointMonotone.Riesz.SmallDividedDifference",
      "module": "FivePointMonotone.TaskStatements.Riesz",
      "card": "Tasks/Riesz/RZ-11.md",
      "deps": [],
      "status": "complete",
      "issue": 24,
      "issueUrl": "https://github.com/Phat-137/Schwartz-5PointEnergyDLC/issues/24"
    },
    {
      "id": "RZ-12",
      "title": "重复节点 Hermite 递推与实余项",
      "group": "RZ",
      "statement": "FivePointMonotone.Riesz.HermiteRemainderOn",
      "module": "FivePointMonotone.TaskStatements.Riesz",
      "card": "Tasks/Riesz/RZ-12.md",
      "deps": [],
      "status": "complete",
      "issue": 25,
      "issueUrl": "https://github.com/Phat-137/Schwartz-5PointEnergyDLC/issues/25"
    },
    {
      "id": "RZ-13",
      "title": "临界参考曲线的能量下插值",
      "group": "RZ",
      "statement": "FivePointMonotone.Riesz.CriticalReferenceEnergy",
      "module": "FivePointMonotone.TaskStatements.Riesz",
      "card": "Tasks/Riesz/RZ-13.md",
      "deps": [
        "RZ-3",
        "RZ-10",
        "RZ-12"
      ],
      "status": "claimed",
      "issue": 26,
      "issueUrl": "https://github.com/Phat-137/Schwartz-5PointEnergyDLC/issues/26",
      "claimedBy": "dtq1997",
      "claimUrl": "https://github.com/Phat-137/Schwartz-5PointEnergyDLC/issues/26#issuecomment-7462818223"
    },
    {
      "id": "RZ-14",
      "title": "临界参考曲线的均值梯度双侧包围",
      "group": "RZ",
      "statement": "FivePointMonotone.Riesz.CriticalReferenceGradient",
      "module": "FivePointMonotone.TaskStatements.Riesz",
      "card": "Tasks/Riesz/RZ-14.md",
      "deps": [
        "RZ-3",
        "RZ-10",
        "RZ-12",
        "RZ-13"
      ],
      "status": "claimed",
      "issue": 27,
      "issueUrl": "https://github.com/Phat-137/Schwartz-5PointEnergyDLC/issues/27",
      "claimedBy": "dtq1997",
      "claimUrl": "https://github.com/Phat-137/Schwartz-5PointEnergyDLC/issues/27#issuecomment-7463010319"
    },
    {
      "id": "RZ-15",
      "title": "大指数窄条带的驻点排除",
      "group": "RZ",
      "statement": "FivePointMonotone.Riesz.LargeStripStationaryExclusion",
      "module": "FivePointMonotone.TaskStatements.Riesz",
      "card": "Tasks/Riesz/RZ-15.md",
      "deps": [
        "RZ-10"
      ],
      "status": "complete",
      "issue": 28,
      "issueUrl": "https://github.com/Phat-137/Schwartz-5PointEnergyDLC/issues/28"
    },
    {
      "id": "RZ-16",
      "title": "相变指数两端的有理幂证书",
      "group": "RZ",
      "statement": "FivePointMonotone.Riesz.PhaseEndpointSigns",
      "module": "FivePointMonotone.TaskStatements.Riesz",
      "card": "Tasks/Riesz/RZ-16.md",
      "deps": [
        "RZ-3"
      ],
      "status": "complete",
      "issue": 29,
      "issueUrl": "https://github.com/Phat-137/Schwartz-5PointEnergyDLC/issues/29"
    },
    {
      "id": "RZ-17",
      "title": "有理核的唯一极小构型",
      "group": "RZ",
      "statement": "FivePointMonotone.Riesz.RationalKernelMinimum",
      "module": "FivePointMonotone.TaskStatements.Riesz",
      "card": "Tasks/Riesz/RZ-17.md",
      "deps": [
        "F-1",
        "F-3",
        "F-12"
      ],
      "status": "claimed",
      "issue": 30,
      "issueUrl": "https://github.com/Phat-137/Schwartz-5PointEnergyDLC/issues/30",
      "claimedBy": "Fenyutanchan",
      "claimUrl": "https://github.com/Phat-137/Schwartz-5PointEnergyDLC/issues/30#issuecomment-7463855502"
    },
    {
      "id": "G-1",
      "title": "驻点应力的负方向与三维满张成",
      "group": "G",
      "statement": "FivePointMonotone.Geometry.StationaryRank",
      "module": "FivePointMonotone.TaskStatements.Geometry",
      "card": "Tasks/Geometry/G-1.md",
      "deps": [
        "F-1",
        "G-13"
      ],
      "status": "complete",
      "issue": 31,
      "issueUrl": "https://github.com/Phat-137/Schwartz-5PointEnergyDLC/issues/31"
    },
    {
      "id": "G-2",
      "title": "正重心与秩二应力分解",
      "group": "G",
      "statement": "FivePointMonotone.Geometry.StressDecomposition",
      "module": "FivePointMonotone.TaskStatements.Geometry",
      "card": "Tasks/Geometry/G-2.md",
      "deps": [
        "F-1",
        "G-1",
        "G-13"
      ],
      "status": "claimed",
      "issue": 32,
      "issueUrl": "https://github.com/Phat-137/Schwartz-5PointEnergyDLC/issues/32",
      "claimedBy": "dtq1997",
      "claimUrl": "https://github.com/Phat-137/Schwartz-5PointEnergyDLC/issues/32#issuecomment-7461481440"
    },
    {
      "id": "G-3",
      "title": "居中三角形的正重心与三次参数恒等式",
      "group": "G",
      "statement": "FivePointMonotone.Geometry.CenteredTriangleParameters",
      "module": "FivePointMonotone.TaskStatements.Geometry",
      "card": "Tasks/Geometry/G-3.md",
      "deps": [],
      "status": "complete",
      "issue": 33,
      "issueUrl": "https://github.com/Phat-137/Schwartz-5PointEnergyDLC/issues/33"
    },
    {
      "id": "G-4",
      "title": "三条固定边的等腰能量比较",
      "group": "G",
      "statement": "FivePointMonotone.Geometry.TriangleEdgeComparison",
      "module": "FivePointMonotone.TaskStatements.Geometry",
      "card": "Tasks/Geometry/G-4.md",
      "deps": [
        "F-7",
        "G-3",
        "G-15",
        "G-16"
      ],
      "status": "claimed",
      "issue": 34,
      "issueUrl": "https://github.com/Phat-137/Schwartz-5PointEnergyDLC/issues/34",
      "claimedBy": "Fenyutanchan",
      "claimUrl": "https://github.com/Phat-137/Schwartz-5PointEnergyDLC/issues/34#issuecomment-7462540775"
    },
    {
      "id": "G-5",
      "title": "圆心位于三角形内或边界时的镜像归约",
      "group": "G",
      "statement": "FivePointMonotone.Geometry.CenteredTriangleReduction",
      "module": "FivePointMonotone.TaskStatements.Geometry",
      "card": "Tasks/Geometry/G-5.md",
      "deps": [
        "F-1",
        "F-8",
        "G-3",
        "G-4",
        "G-14",
        "G-17"
      ],
      "status": "claimed",
      "issue": 35,
      "issueUrl": "https://github.com/Phat-137/Schwartz-5PointEnergyDLC/issues/35",
      "claimedBy": "Fenyutanchan",
      "claimUrl": "https://github.com/Phat-137/Schwartz-5PointEnergyDLC/issues/35#issuecomment-7463157744"
    },
    {
      "id": "G-6",
      "title": "一固定点镜面的正四棱锥归约",
      "group": "G",
      "statement": "FivePointMonotone.Geometry.OneFixedReduction",
      "module": "FivePointMonotone.TaskStatements.Geometry",
      "card": "Tasks/Geometry/G-6.md",
      "deps": [
        "F-1",
        "F-2"
      ],
      "status": "complete",
      "issue": 36,
      "issueUrl": "https://github.com/Phat-137/Schwartz-5PointEnergyDLC/issues/36"
    },
    {
      "id": "G-7",
      "title": "开半圆坐标和偏离弧中点时的排除",
      "group": "G",
      "statement": "FivePointMonotone.Geometry.OpenSemicircleExclusion",
      "module": "FivePointMonotone.TaskStatements.Geometry",
      "card": "Tasks/Geometry/G-7.md",
      "deps": [
        "F-1",
        "G-14",
        "G-18"
      ],
      "status": "claimed",
      "issue": 37,
      "issueUrl": "https://github.com/Phat-137/Schwartz-5PointEnergyDLC/issues/37",
      "claimedBy": "Fenyutanchan",
      "claimUrl": "https://github.com/Phat-137/Schwartz-5PointEnergyDLC/issues/37#issuecomment-7462158855"
    },
    {
      "id": "G-8",
      "title": "镜面与全部正交对称构型分类",
      "group": "G",
      "statement": "FivePointMonotone.Geometry.SymmetricClassification",
      "module": "FivePointMonotone.TaskStatements.Geometry",
      "card": "Tasks/Geometry/G-8.md",
      "deps": [
        "F-1",
        "F-2",
        "F-3",
        "F-5",
        "F-6",
        "F-8",
        "F-14",
        "G-5",
        "G-6",
        "G-7",
        "G-19"
      ],
      "status": "claimed",
      "issue": 38,
      "issueUrl": "https://github.com/Phat-137/Schwartz-5PointEnergyDLC/issues/38",
      "claimedBy": "dtq1997",
      "claimUrl": "https://github.com/Phat-137/Schwartz-5PointEnergyDLC/issues/38#issuecomment-7464562738"
    },
    {
      "id": "G-9",
      "title": "三点平面的镜面对称能量比较",
      "group": "G",
      "statement": "FivePointMonotone.Geometry.ThreePointPlaneComparison",
      "module": "FivePointMonotone.TaskStatements.Geometry",
      "card": "Tasks/Geometry/G-9.md",
      "deps": [
        "F-1",
        "F-2",
        "G-8"
      ],
      "status": "claimed",
      "issue": 39,
      "issueUrl": "https://github.com/Phat-137/Schwartz-5PointEnergyDLC/issues/39",
      "claimedBy": "qq290637843",
      "claimUrl": "https://github.com/Phat-137/Schwartz-5PointEnergyDLC/issues/39#issuecomment-7464970861"
    },
    {
      "id": "G-10",
      "title": "Gale 比值排序与二十条严格内积关系",
      "group": "G",
      "statement": "FivePointMonotone.Geometry.GaleOrdering",
      "module": "FivePointMonotone.TaskStatements.Geometry",
      "card": "Tasks/Geometry/G-10.md",
      "deps": [
        "F-1",
        "F-2",
        "F-8",
        "G-1",
        "G-2",
        "G-9",
        "G-13",
        "G-20",
        "G-21"
      ],
      "status": "claimed",
      "issue": 40,
      "issueUrl": "https://github.com/Phat-137/Schwartz-5PointEnergyDLC/issues/40",
      "claimedBy": "dtq1997",
      "claimUrl": "https://github.com/Phat-137/Schwartz-5PointEnergyDLC/issues/40#issuecomment-7465286270"
    },
    {
      "id": "G-11",
      "title": "Gale 平面行和应力列方程",
      "group": "G",
      "statement": "FivePointMonotone.Geometry.GaleLinearIdentities",
      "module": "FivePointMonotone.TaskStatements.Geometry",
      "card": "Tasks/Geometry/G-11.md",
      "deps": [
        "G-9"
      ],
      "status": "claimed",
      "issue": 41,
      "issueUrl": "https://github.com/Phat-137/Schwartz-5PointEnergyDLC/issues/41",
      "claimedBy": "qq290637843",
      "claimUrl": "https://github.com/Phat-137/Schwartz-5PointEnergyDLC/issues/41#issuecomment-7465203373"
    },
    {
      "id": "G-12",
      "title": "等长邻边筛选与 Gram 自同构排除",
      "group": "G",
      "statement": "FivePointMonotone.Geometry.EqualNeighborScreen",
      "module": "FivePointMonotone.TaskStatements.Geometry",
      "card": "Tasks/Geometry/G-12.md",
      "deps": [
        "F-1",
        "F-2",
        "F-6",
        "F-7",
        "G-8"
      ],
      "status": "claimed",
      "issue": 42,
      "issueUrl": "https://github.com/Phat-137/Schwartz-5PointEnergyDLC/issues/42",
      "claimedBy": "dtq1997",
      "claimUrl": "https://github.com/Phat-137/Schwartz-5PointEnergyDLC/issues/42#issuecomment-7465086602"
    },
    {
      "id": "G-13",
      "title": "球面切向驻点方程与应力列核",
      "group": "G",
      "statement": "FivePointMonotone.Geometry.SphereStationarity",
      "module": "FivePointMonotone.TaskStatements.Geometry",
      "card": "Tasks/Geometry/G-13.md",
      "deps": [
        "F-1"
      ],
      "status": "complete",
      "issue": 43,
      "issueUrl": "https://github.com/Phat-137/Schwartz-5PointEnergyDLC/issues/43"
    },
    {
      "id": "G-14",
      "title": "三固定点镜面的中点严格凸性",
      "group": "G",
      "statement": "FivePointMonotone.Geometry.MirrorMidpointAnalysis",
      "module": "FivePointMonotone.TaskStatements.Geometry",
      "card": "Tasks/Geometry/G-14.md",
      "deps": [
        "F-1"
      ],
      "status": "complete",
      "issue": 44,
      "issueUrl": "https://github.com/Phat-137/Schwartz-5PointEnergyDLC/issues/44"
    },
    {
      "id": "G-15",
      "title": "固定三角形参数区间与连续三次根分支",
      "group": "G",
      "statement": "FivePointMonotone.Geometry.CenteredTriangleBranches",
      "module": "FivePointMonotone.TaskStatements.Geometry",
      "card": "Tasks/Geometry/G-15.md",
      "deps": [
        "G-3"
      ],
      "status": "complete",
      "issue": 45,
      "issueUrl": "https://github.com/Phat-137/Schwartz-5PointEnergyDLC/issues/45"
    },
    {
      "id": "G-16",
      "title": "三次根和的导数与严格单调性",
      "group": "G",
      "statement": "FivePointMonotone.Geometry.CubicRootSumComparison",
      "module": "FivePointMonotone.TaskStatements.Geometry",
      "card": "Tasks/Geometry/G-16.md",
      "deps": [],
      "status": "complete",
      "issue": 46,
      "issueUrl": "https://github.com/Phat-137/Schwartz-5PointEnergyDLC/issues/46"
    },
    {
      "id": "G-17",
      "title": "等腰最优中点与七条镜像边下界",
      "group": "G",
      "statement": "FivePointMonotone.Geometry.MirrorPairComparison",
      "module": "FivePointMonotone.TaskStatements.Geometry",
      "card": "Tasks/Geometry/G-17.md",
      "deps": [
        "G-3",
        "G-14",
        "G-15",
        "G-16"
      ],
      "status": "claimed",
      "issue": 47,
      "issueUrl": "https://github.com/Phat-137/Schwartz-5PointEnergyDLC/issues/47",
      "claimedBy": "Fenyutanchan",
      "claimUrl": "https://github.com/Phat-137/Schwartz-5PointEnergyDLC/issues/47#issuecomment-7462930546"
    },
    {
      "id": "G-18",
      "title": "弧中点三固定点情形的两种严格降能变换",
      "group": "G",
      "statement": "FivePointMonotone.Geometry.CenteredOpenArcDescent",
      "module": "FivePointMonotone.TaskStatements.Geometry",
      "card": "Tasks/Geometry/G-18.md",
      "deps": [
        "F-1",
        "G-14"
      ],
      "status": "complete",
      "issue": 48,
      "issueUrl": "https://github.com/Phat-137/Schwartz-5PointEnergyDLC/issues/48"
    },
    {
      "id": "G-19",
      "title": "五点正交稳定子的镜面与半转归约",
      "group": "G",
      "statement": "FivePointMonotone.Geometry.OrthogonalStabilizerReduction",
      "module": "FivePointMonotone.TaskStatements.Geometry",
      "card": "Tasks/Geometry/G-19.md",
      "deps": [
        "F-1"
      ],
      "status": "complete",
      "issue": 49,
      "issueUrl": "https://github.com/Phat-137/Schwartz-5PointEnergyDLC/issues/49"
    },
    {
      "id": "G-20",
      "title": "垂直平分大圆的两侧条件",
      "group": "G",
      "statement": "FivePointMonotone.Geometry.BisectorSeparation",
      "module": "FivePointMonotone.TaskStatements.Geometry",
      "card": "Tasks/Geometry/G-20.md",
      "deps": [
        "F-1",
        "F-2",
        "G-8"
      ],
      "status": "claimed",
      "issue": 50,
      "issueUrl": "https://github.com/Phat-137/Schwartz-5PointEnergyDLC/issues/50",
      "claimedBy": "dtq1997",
      "claimUrl": "https://github.com/Phat-137/Schwartz-5PointEnergyDLC/issues/50#issuecomment-7464896055"
    },
    {
      "id": "G-21",
      "title": "正 Plücker 坐标与互补行列式",
      "group": "G",
      "statement": "FivePointMonotone.Geometry.GaleCofactorIdentities",
      "module": "FivePointMonotone.TaskStatements.Geometry",
      "card": "Tasks/Geometry/G-21.md",
      "deps": [],
      "status": "complete",
      "issue": 51,
      "issueUrl": "https://github.com/Phat-137/Schwartz-5PointEnergyDLC/issues/51"
    },
    {
      "id": "B01",
      "title": "完备枚举与规范弦序表",
      "group": "B",
      "statement": "FivePointMonotone.OrderCertificate.EnumerationComplete",
      "module": "FivePointMonotone.TaskStatements.Orders",
      "card": "Tasks/Orders/B01.md",
      "deps": [],
      "status": "claimed",
      "issue": 52,
      "issueUrl": "https://github.com/Phat-137/Schwartz-5PointEnergyDLC/issues/52",
      "claimedBy": "dtq1997",
      "claimUrl": "https://github.com/Phat-137/Schwartz-5PointEnergyDLC/issues/52#issuecomment-7466340056"
    },
    {
      "id": "B02",
      "title": "全部固定弦序证书的接受定理",
      "group": "B",
      "statement": "FivePointMonotone.OrderCertificate.AllBatchesAccepted",
      "module": "FivePointMonotone.TaskStatements.Coverage",
      "card": "Tasks/Orders/B02.md",
      "deps": [],
      "status": "claimed",
      "numeric": {
        "witnesses": 1731,
        "claims": 15850
      },
      "issue": 53,
      "issueUrl": "https://github.com/Phat-137/Schwartz-5PointEnergyDLC/issues/53",
      "claimedBy": "dtq1997",
      "claimUrl": "https://github.com/Phat-137/Schwartz-5PointEnergyDLC/issues/53#issuecomment-7466898315"
    },
    {
      "id": "B03",
      "title": "族外极小者产生保留弦序",
      "group": "B",
      "statement": "FivePointMonotone.OrderCertificate.GeometricAdmissibility",
      "module": "FivePointMonotone.TaskStatements.Lifts",
      "card": "Tasks/Orders/B03.md",
      "deps": [
        "F-1",
        "F-2",
        "F-8",
        "G-10",
        "G-12",
        "G-13"
      ],
      "status": "claimed",
      "issue": 54,
      "issueUrl": "https://github.com/Phat-137/Schwartz-5PointEnergyDLC/issues/54",
      "claimedBy": "dtq1997",
      "claimUrl": "https://github.com/Phat-137/Schwartz-5PointEnergyDLC/issues/54#issuecomment-7465408120"
    },
    {
      "id": "B04",
      "title": "二因子约束由真实构型满足",
      "group": "B",
      "statement": "FivePointMonotone.OrderCertificate.TwoFactorLift",
      "module": "FivePointMonotone.TaskStatements.Lifts",
      "card": "Tasks/Orders/B04.md",
      "deps": [
        "F-1",
        "F-4",
        "F-5",
        "F-13",
        "G-11"
      ],
      "status": "claimed",
      "issue": 55,
      "issueUrl": "https://github.com/Phat-137/Schwartz-5PointEnergyDLC/issues/55",
      "claimedBy": "qq290637843",
      "claimUrl": "https://github.com/Phat-137/Schwartz-5PointEnergyDLC/issues/55#issuecomment-7465456672"
    },
    {
      "id": "B07",
      "title": "弦序的距离与边力增量展开",
      "group": "B",
      "statement": "FivePointMonotone.OrderCertificate.PrefixExpansion",
      "module": "FivePointMonotone.TaskStatements.Lifts",
      "card": "Tasks/Orders/B07.md",
      "deps": [],
      "status": "claimed",
      "issue": 56,
      "issueUrl": "https://github.com/Phat-137/Schwartz-5PointEnergyDLC/issues/56",
      "claimedBy": "txia36079-bot",
      "claimUrl": "https://github.com/Phat-137/Schwartz-5PointEnergyDLC/issues/56#issuecomment-7461394545"
    },
    {
      "id": "B08",
      "title": "三因子约束及强化行由真实构型满足",
      "group": "B",
      "statement": "FivePointMonotone.OrderCertificate.ThreeFactorLift",
      "module": "FivePointMonotone.TaskStatements.Lifts",
      "card": "Tasks/Orders/B08.md",
      "deps": [
        "F-1",
        "F-2",
        "F-4",
        "F-5",
        "F-13",
        "G-11",
        "G-12"
      ],
      "status": "claimed",
      "issue": 57,
      "issueUrl": "https://github.com/Phat-137/Schwartz-5PointEnergyDLC/issues/57",
      "claimedBy": "dtq1997",
      "claimUrl": "https://github.com/Phat-137/Schwartz-5PointEnergyDLC/issues/57#issuecomment-7465707711"
    },
    {
      "id": "B05",
      "title": "整数重放的通用正确性",
      "group": "B",
      "statement": "FivePointMonotone.OrderCertificate.ReplaySound",
      "module": "FivePointMonotone.TaskStatements.Orders",
      "card": "Tasks/Orders/B05.md",
      "deps": [],
      "status": "complete",
      "issue": 58,
      "issueUrl": "https://github.com/Phat-137/Schwartz-5PointEnergyDLC/issues/58"
    },
    {
      "id": "B06",
      "title": "合并证书与全弦序覆盖",
      "group": "B",
      "statement": "FivePointMonotone.OrderCertificate.CoverageComplete",
      "module": "FivePointMonotone.TaskStatements.Coverage",
      "card": "Tasks/Orders/B06.md",
      "deps": [
        "B01",
        "B02"
      ],
      "status": "claimed",
      "issue": 59,
      "issueUrl": "https://github.com/Phat-137/Schwartz-5PointEnergyDLC/issues/59",
      "claimedBy": "qq290637843",
      "claimUrl": "https://github.com/Phat-137/Schwartz-5PointEnergyDLC/issues/59#issuecomment-7466562169"
    },
    {
      "id": "M-1",
      "title": "有限区间完全单调势主定理",
      "group": "M",
      "statement": "FivePointMonotone.Main.FiniteIntervalClassification",
      "module": "FivePointMonotone.TaskStatements.Main",
      "card": "Tasks/Main/M-1.md",
      "deps": [
        "F-1",
        "F-2",
        "F-3",
        "F-4",
        "F-13",
        "F-9",
        "M-3"
      ],
      "status": "claimed",
      "issue": 60,
      "issueUrl": "https://github.com/Phat-137/Schwartz-5PointEnergyDLC/issues/60",
      "claimedBy": "dtq1997",
      "claimUrl": "https://github.com/Phat-137/Schwartz-5PointEnergyDLC/issues/60#issuecomment-7465623888"
    },
    {
      "id": "M-2",
      "title": "整个正半轴上的完全单调势推论",
      "group": "M",
      "statement": "FivePointMonotone.Main.PositiveHalfLineClassification",
      "module": "FivePointMonotone.TaskStatements.Main",
      "card": "Tasks/Main/M-2.md",
      "deps": [
        "F-10",
        "M-3"
      ],
      "status": "claimed",
      "issue": 61,
      "issueUrl": "https://github.com/Phat-137/Schwartz-5PointEnergyDLC/issues/61",
      "claimedBy": "dtq1997",
      "claimUrl": "https://github.com/Phat-137/Schwartz-5PointEnergyDLC/issues/61#issuecomment-7465675459"
    },
    {
      "id": "M-3",
      "title": "高阶势的族外排除与全部极小构型",
      "group": "M",
      "statement": "FivePointMonotone.Main.HighMinimumReduction",
      "module": "FivePointMonotone.TaskStatements.Main",
      "card": "Tasks/Main/M-3.md",
      "deps": [
        "F-1",
        "F-2",
        "F-4",
        "F-6",
        "F-8",
        "F-13",
        "G-8",
        "B03",
        "B04",
        "B05",
        "B06",
        "B07",
        "B08"
      ],
      "status": "claimed",
      "issue": 62,
      "issueUrl": "https://github.com/Phat-137/Schwartz-5PointEnergyDLC/issues/62",
      "claimedBy": "dtq1997",
      "claimUrl": "https://github.com/Phat-137/Schwartz-5PointEnergyDLC/issues/62#issuecomment-7465560016"
    }
  ],
  "contributors": [
    {
      "login": "Phat-137",
      "leanLines": 2082,
      "isHost": true,
      "profileUrl": "https://github.com/Phat-137",
      "avatarUrl": "https://avatars.githubusercontent.com/u/59987735?v=4"
    },
    {
      "login": "Fenyutanchan",
      "leanLines": 2479,
      "isHost": false,
      "profileUrl": "https://github.com/Fenyutanchan",
      "avatarUrl": "https://avatars.githubusercontent.com/u/32387646?v=4"
    },
    {
      "login": "dtq1997",
      "leanLines": 6490,
      "isHost": false,
      "profileUrl": "https://github.com/dtq1997",
      "avatarUrl": "https://avatars.githubusercontent.com/u/33800880?v=4"
    },
    {
      "login": "qq290637843",
      "leanLines": 33730,
      "isHost": false,
      "profileUrl": "https://github.com/qq290637843",
      "avatarUrl": "https://avatars.githubusercontent.com/u/52362189?v=4"
    },
    {
      "login": "DivergentNonsense",
      "leanLines": 512,
      "isHost": false,
      "profileUrl": "https://github.com/DivergentNonsense",
      "avatarUrl": "https://avatars.githubusercontent.com/u/40524687?v=4"
    }
  ],
  "sourceCount": 78
};
