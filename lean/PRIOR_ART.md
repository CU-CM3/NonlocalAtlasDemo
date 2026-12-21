# 五篇核心论文的已有形式化与可复用代码

检索日为 2026-12-21，纽约时间。文献范围见[五篇文章与证明入口](README.md)。本页检索了较新的软件和公开形式化项目，仅用于查找现有工作与可复用代码，未向研究语料或证明依据加入 2021 年之后的论文。

**C2 已有直接关联的 Lean 代码。** PaperLib 明列了论文 DOI，并给出了非局部散度、伴随与积分恒等式。其余四篇也有相近工具或局部结果。此次未找到逐条对应所选版本、覆盖全部 23 条 Theorem 的成套证明。尚不能声称这五篇或其中某条定理是全球首次形式化。

## 分篇核对

| 论文与所用版本 | 可核查的已有工作 | 认领完整结果前还缺什么 |
| --- | --- | --- |
| [C2](https://doi.org/10.1142/S0218202512500546) · 2011 作者预印本 | [PaperLib 文献映射](https://github.com/google-deepmind/formal-papers/blob/7b664f60433b2251dcf2a08c1247a30110d89a99/annotations/PaperLib/Analysis/PDE/NonlocalVectorCalculus.jsonl#L2-L3) 按论文 DOI 关联了定义和定理。见下文。 | 分别核对 3.1、4.1 的散度、梯度、旋度三个分支，检查算子符号、定义域、支撑与可积性。DOI 无法确定对方采用了 2011 年预印本的编号。 |
| [N2](https://doi.org/10.1137/130942644) · 2014 正式版 | [PDEAtlas 闭子空间 Lax–Milgram](https://github.com/lean-dojo/PDEAtlas/blob/31093401370ba22116568624ad96f6999631386e/PDE/Analysis/Variational/LaxMilgram/Subspace.lean#L39-L58) 给出弱解及范数估计。PeriLean 有另一类离散算子的联合趋限证明。 | 从本文空间和双线性型推出参数一致估计、紧性与逼近性质，分别核对 2.9 的任意联合路径与 3.13 的网格限制。 |
| [S02](https://doi.org/10.1137/15M1039857) · 2016 正式版 | [Tau Ceti 的环面 Fourier 乘子](https://github.com/TauCetiProject/TauCeti/blob/8da081f38942c3b2b4930ac863f772106d6ef9d8/TauCeti/Analysis/Fourier/Torus/Multiplier.lean) 提供 Parseval 恒等式、算子范数和有界符号下的强收敛。另有[局部 Allen–Cahn 项目的附录 A](https://www.preprints.org/manuscript/202609.2113) 处理抽象梯度流与离散 Grönwall 步。 | 需要本文的非局部核符号估计、Fourier 截断一致常数、正则性和非线性随时间的误差控制。 |
| [N3](https://doi.org/10.1016/j.amc.2017.01.061) · 2017 正式版 | [PaperLib 非局部能量空间](https://github.com/google-deepmind/formal-papers/blob/7b664f60433b2251dcf2a08c1247a30110d89a99/PaperLib/Analysis/PDE/NonlocalEnergy/Hilbert.lean) 有完备性和到 L² 的嵌入。其体积约束涉及外层置零。 | 要另证零均值 Neumann 空间的估计、通量相容性与局部极限，保留 3.10 的光滑延拓和 3.11 的一阶矩要求。 |
| [S12](https://arxiv.org/abs/2001.00649v2) · 2020 年 v2 | PeriLean 有基函数再现与多维 Fourier 符号截断估计。DeepMind 2020 年库的完整 arXiv 目录无该编号，见下文。 | 要识别本文的向量 Navier 算子、RK 插值及配点网格，证明稳定性、一致性、求积矩与频率条件，并核对 4.10 与 5.6 各自的收敛条件。 |

### C2 已有成果的实际范围

[非局部向量微积分源码](https://github.com/google-deepmind/formal-papers/blob/7b664f60433b2251dcf2a08c1247a30110d89a99/PaperLib/Analysis/PDE/NonlocalVectorCalculus.lean#L491-L635) 中的 `PDE.IsAntisymKernel.integral_mul_nonlocalDiv_eq` 在反对称核、s-有限测度和两项乘积可积的条件下给出散度的伴随积分恒等式。`setIntegral_nonlocalDivOn_eq_neg_diff` 给出受限区域的散度积分分拆，`setIntegral_mul_nonlocalDivOn_nonlocalGrad_eq` 给出相关 Green 恒等式。[另一篇 2014 年论文的 Lean 文件](https://github.com/google-deepmind/formal-papers-2014/blob/4459a6d58ed9e38138d06774379201d283e0b3d4/arxiv/1411.1817/Papers/arxiv_1411_1817/ConvectionDiffusion.lean#L482-L536) 有这些声明的调用实例。

文献映射把多条声明和多篇论文放在同一条记录中。即使上游注明 `exactMatch`，仍需单独对照每个结论版本。尤其要区分此处名为 `nonlocalGrad` 的散度伴随与 C2 中独立定义的梯度算子。

### S12 的检索与 PeriLean 的边界

按 [Formal Papers 目录约定](https://github.com/google-deepmind/formal-papers#organization-of-downstream-formal-papers--repositories)，检查 [2020 年库提交 de9e007 的 arxiv 目录](https://github.com/google-deepmind/formal-papers-2020/tree/de9e00702beb677229bd1134aabfdf49be910caf/arxiv)。[GitHub 目录树](https://api.github.com/repos/google-deepmind/formal-papers-2020/git/trees/72e779e17f197e658abc5ef33860c0deef6543b0) 返回 693 个条目，`truncated=false`，`2001.00518` 后是 `2001.00865`，中间没有 `2001.00649`。另查同一提交下的 journals 和 other 目录名，未见对应记录。这个观察只限于该次快照。

[PeriLean 提交 3d7894b](https://github.com/Fisfzy/Perilean/tree/3d7894b6b4ca80bcc6063f50b207b4e06cba2739) 涵盖固体力学、键型与态型近场动力学、复材和 FFT-PDDO。查看源文件可进一步区分三个层次。

- [Basic.lean](https://github.com/Fisfzy/Perilean/blob/3d7894b6b4ca80bcc6063f50b207b4e06cba2739/verifications/FFTPDDO/PeriLean/FFTPDDO/Basic.lean#L276-L305) 的 `pddoOperator_reproduces_basis` 使用形状矩阵证书处理有限粒子基函数再现。
- [SymbolTruncation.lean](https://github.com/Fisfzy/Perilean/blob/3d7894b6b4ca80bcc6063f50b207b4e06cba2739/verifications/FFTPDDO/PeriLean/FFTPDDO/SymbolTruncation.lean#L982-L1037) 的 `fourierSymbolMD_truncation_error_delta_le` 控制多维 PDDO Fourier 符号截断误差。
- [Convergence.lean](https://github.com/Fisfzy/Perilean/blob/3d7894b6b4ca80bcc6063f50b207b4e06cba2739/verifications/FFTPDDO/PeriLean/FFTPDDO/Convergence.lean#L236-L260) 的 `stationaryBVP_converges` 在周期背景网格上，以统一稳定性、离散解和内部及边界残差估计为前提，推出两个参数趋零时的节点一致收敛。若用于 S12，仍须从原文格式推出这些前提，并证明节点误差与原文误差范数间的联系。

## 如何复用

1. 先用本项目 [Lake 配置](lakefile.toml) 固定的 Mathlib。可检查 [Fubini 与积分换序](https://github.com/leanprover-community/mathlib4/blob/68bc12adcc1f725a42c969d4cd2d46af1c71f7c8/Mathlib/MeasureTheory/Integral/Prod.lean)、[Lax–Milgram](https://github.com/leanprover-community/mathlib4/blob/68bc12adcc1f725a42c969d4cd2d46af1c71f7c8/Mathlib/Analysis/InnerProductSpace/LaxMilgram.lean) 和[多维环面 Fourier 基](https://github.com/leanprover-community/mathlib4/blob/68bc12adcc1f725a42c969d4cd2d46af1c71f7c8/Mathlib/Analysis/Fourier/AddCircleMulti.lean)。
2. 若需同时引入外部库，可单独验证 Lean 4.37.0 环境。[PaperLib 的依赖清单](https://github.com/google-deepmind/formal-papers/blob/7b664f60433b2251dcf2a08c1247a30110d89a99/lake-manifest.json#L4-L27) 和 [PDEAtlas 的依赖清单](https://github.com/lean-dojo/PDEAtlas/blob/31093401370ba22116568624ad96f6999631386e/lake-manifest.json#L4-L27) 都锁定 Mathlib `b19a33db`，分别锁定 Tau Ceti `8da081f3` 和 SymLean `a5837503`。PeriLean 的 [FFT-PDDO 包](https://github.com/Fisfzy/Perilean/blob/3d7894b6b4ca80bcc6063f50b207b4e06cba2739/verifications/FFTPDDO/README.md) 使用 4.36.0。版本信息不能保证跨库合编成功。
3. 对每个实际引用的声明运行 `#print axioms` 并核查定义、前提、版本和结论。[PaperLib 文档](https://github.com/google-deepmind/formal-papers#formalization-accuracy-expect-mistakes) 明确提到部分结果可能依赖经标记的额外公理。本次仅检查外部源文件与清单，未独立编译这些外部项目。

口述的 TaoCity、TaoSetty 很可能都指 [Tau Ceti](https://taucetiproject.org/)。侯老师团队发布的项目包括 [SymLean](https://lean-dojo.github.io/SymLean/)（符号计算）、[PDEAtlas](https://lean-dojo.github.io/PDEAtlas/)（偏微分方程）和 [BlowupZoo](https://github.com/lean-dojo/BlowupZoo)（奇性与非唯一性）。SlimLean 很可能指 SymLean，单凭 Proof 这个片段无法确认另一个库名。

## 检索方法及局限

- 在公开网页分别用论文完整题名搭配 Lean、Lean4、Isabelle、Coq、Rocq、formalization，另以 DOI 搭配 Lean4 和 theorem prover，再限域 GitHub 查题名或 DOI。补查 arXiv 全文关键词 nonlocal vector calculus、peridynamic、asymptotically compatible 和 Allen-Cahn。
- 在 GitHub 搜索公开 Lean 仓库和默认分支源码，检索词包括 `peridynamics language:Lean is:public`、`AllenCahn`、`Nonlocal`、`asymptotically compatible`。按 DOI 查 Formal Papers 2011 至 2021 年分库，再单独核对 PaperLib 中 Nonlocal、NonlocalVectorCalculus 及 NonlocalEnergy 的文献映射。五篇按各自所用版本列出，检索外部代码时未按研究语料截止年过滤。
- 检索索引会漏掉长行、不同命名和未收录项目。例如 C2 的 DOI 关键字检索未命中，直接打开文献映射才找到了记录。未公开、未被索引、改名或只形式化某个等价引理的工作仍可能存在。任何优先权判断都应限定到具体定理、版本、假设和可复核的发表时间。
