# 与四个公开 Lean 项目对接

**尚未编译。** 这个可选包有独立的 Lean 4.37.0 工具链。只核对了上游声明、依赖清单和项目摘录，尚未执行 Lake 联合构建、核查公理输出或完成原文忠实性审查。下面的代码均为待检验的证明草稿，不改变 atlas 中的判定。

| 文件与对应记录 | 代码在做什么 | 待核对或补全 |
| --- | --- | --- |
| [C2Adjoint.lean](C2Adjoint.lean) · `C2-T3.1@1`、`C2-T4.1@1` | 复用 [PaperLib 的非局部散度伴随与内部消去](https://github.com/google-deepmind/formal-papers/blob/7b664f60433b2251dcf2a08c1247a30110d89a99/PaperLib/Analysis/PDE/NonlocalVectorCalculus.lean#L491-L531)，把外部积分限制到作用域 Ω_c。通量仍在 Ω_s 上取值 | 假设作用域可测、相关被积式可积。仅处理散度及其伴随，尚缺梯度与旋度两支 |
| [N2Galerkin.lean](N2Galerkin.lean) · `N2-theorem-2-6@1` | 复用 [Tau Ceti 的 Galerkin 正交性和 Céa 引理](https://github.com/TauCetiProject/TauCeti/blob/8da081f38942c3b2b4930ac863f772106d6ef9d8/TauCeti/NumericalAnalysis/Galerkin/QuasiOptimality.lean#L134)，由两条弱方程、强制性、有界性和最佳逼近误差趋零，推出固定模型的 C₂/C₁ 界及收敛 | 需构造具体载荷、连续解和离散解，核对空间稠密性与趋近滤子。联合极限另需论证 |
| [N3Neumann.lean](N3Neumann.lean) · `N3-t3-3@1` | 用 [PDEAtlas 的 Lax–Milgram 解算子](https://github.com/lean-dojo/PDEAtlas/blob/31093401370ba22116568624ad96f6999631386e/PDE/Analysis/Variational/LaxMilgram.lean#L168) 得弱解界，再以解自身为测试函数，将 Poincaré 常数传给 L² 上的解算子 | 需要构造零均值空间和核的双线性型、证明完备性与一致 Poincaré 界，并识别具体逆算子 |
| [N3Moments.lean](N3Moments.lean) · `N3-interior-demo@1` | 用 [SymLean 的 cas](https://lean-dojo.github.io/SymLean/docs/guide/tactics.html) 做连续二阶矩积分与二次函数计算，用 Mathlib 计算每侧 8 个中点的矩缺口 1/256 | 这里考察完整对称邻域内的常数核，不涉及边界、正弦收敛率或原文格式 (36) |

## 复查方法

在本目录使用 Lake。首次运行可能需要下载较多依赖，不能用上一级 Lean 项目的环境代替。可以先单独运行 `lake build N2Galerkin`。各目标独立导入对应模块，避免混用两个库的 PDE 命名空间。

```powershell
lake update
lake build C2Adjoint N2Galerkin N3Neumann N3Moments
lake env lean C2Adjoint.lean
lake env lean N2Galerkin.lean
lake env lean N3Neumann.lean
lake env lean N3Moments.lean
```

各文件尾部的 `#print axioms` 用于查看传递依赖。复查时记录工具链、生成的 `lake-manifest.json`、构建结果和实际公理，确认无占位证明、额外公理或依赖快速原生求值的证明，再逐条对照原文和建模条件。

[lakefile.toml](lakefile.toml) 固定了五个 Git 提交。[PaperLib 清单](https://github.com/google-deepmind/formal-papers/blob/7b664f60433b2251dcf2a08c1247a30110d89a99/lake-manifest.json) 与 [PDEAtlas 清单](https://github.com/lean-dojo/PDEAtlas/blob/31093401370ba22116568624ad96f6999631386e/lake-manifest.json) 共用 [Mathlib 4.37.0](https://github.com/leanprover-community/mathlib4/tree/b19a33db3379b26e9dd8e640ee93c4f0548fca0a)。前者带入 [Tau Ceti](https://github.com/TauCetiProject/TauCeti/tree/8da081f38942c3b2b4930ac863f772106d6ef9d8)，后者带入 [SymLean](https://github.com/lean-dojo/SymLean/tree/a58375037ab62d35f3ddd1adae6d69a85c966606)。这些是开发工具，原论文仍使用 2011、2014 和 2017 年的指定版本。
