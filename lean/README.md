# Nonlocal Atlas · 五篇核心论文的证明步骤与 N5 反例

[N5 反例说明](N5.md)和[源码](Nonlocal/N5.lean)单列于原五篇之外。它检查的是 Theorem 2.1 的一个特例如何违反原误差界。中文原图保留原有收录范围，英文 Atlas 本地分支提供 N5 入口。

这五个旧模块对应 23 条有版本的 Theorem。每个 `-- claim:` 标记下有一条可以检查的引理，附有明确的假设。旧模块只支持这些步骤。新版 [NonlocalKernel](../kernel/README.md) 对相同结论另行登记完整证明和版本核对记录。网页只依据经过该项核对的主定理显示完整验证。

| 论文及版本 | 已写进 Lean 的内容 | 仍需建立 |
| --- | --- | --- |
| [C2 · 非局部向量微积分](Nonlocal/C2.lean) · [2011 作者稿](https://ora.ox.ac.uk/objects/uuid%3A5d9607c1-46cb-48a5-b448-e3079cd04fec/files/mece8c9c0317b56e1cb9f4763c3c8344b) | 3.1、4.1。点积、数乘、叉积的转置，反对称核换元与内外交互通量 | 算子定义域、核支撑和可积性 |
| [N2 · 渐近相容离散](Nonlocal/N2.lean) · [2014 正式版](https://archive.ymsc.tsinghua.edu.cn/pacm_download/192/8699-td14sinum.pdf) | 2.5、2.6、2.7、2.9、3.8、3.11、3.12、3.13、4.5。Céa 估计、紧性与不同趋限路径 | 参数空间、插值及奇异核估计。3.12 目前只覆盖加强条件的情形 |
| [S02 · Allen–Cahn 谱法](Nonlocal/S02.lean) · [2016 正式版](https://www.columbia.edu/~qd2125/Res/dy16sinum.pdf) | 4、5。质量界、误差平方的积分因子与二阶率 | 从 Fourier 系统推出能量、正则性和对 N 一致的累积误差界 |
| [N3 · Neumann 约束](Nonlocal/N3.lean) · [2017 正式版](https://www.columbia.edu/~qd2125/Res/ttd17amc.pdf) | 3.3、3.5、3.10、3.11。逆算子界、弱极限唯一性、屏障比较与左端一阶矩修正 | 零均值空间上的一致 Poincaré 界。混合边界情形另需右侧光滑零延拓、比较原理和残差估计 |
| [S12 · Navier 配点](Nonlocal/S12.lean) · [2020 年 v2](https://arxiv.org/pdf/2001.00649v2) | 2.1、4.1、4.8、4.10、5.1、5.6。能量下界、重构误差、方向符号与两类趋限 | 具体 RK 稳定性、频域统一下界和求积矩。5.6 固定 δ = Mh，4.10 无此限制 |

## 建议先看 N2 定理 2.6

在 [N2.lean](Nonlocal/N2.lean) 搜索 `theorem cea`。固定模型参数后，精确解和离散解在离散空间上有相同的载荷。两式相减，误差与离散检验函数正交。再以强制性和连续性夹住误差能量，得到常数 C₂/C₁ 乘最佳逼近误差的上界。最后由给定的逼近序列推出收敛。代码假设两种解已存在，且有合适的逼近序列。还需在原文的空间中证明这些前提。

## 复验

主包使用 Lean 4.22.0-rc3，Mathlib 固定在 [68bc12ad](https://github.com/leanprover-community/mathlib4/tree/68bc12adcc1f725a42c969d4cd2d46af1c71f7c8)。需要 elan、Git 和 Node.js 22 以上。首次使用在仓库根目录执行以下命令，依赖与缓存下载可能较大。

```powershell
cd lean
lake update
lake exe cache get
lake build
lake env node check.mjs
```

只读单篇可用 `lake env lean Nonlocal/N2.lean`。复验脚本检查实际工具链、Mathlib 提交、六个模块与联合导入、占位符和每个主声明的 `#print axioms`。23 个证明步骤和 1 个反例的主声明使用 Lean 常规公理 `propext`、`Classical.choice`、`Quot.sound`。结果见 [audit.json](audit.json)。源文件按 UTF-8 和 LF 计算 SHA-256。修改声明后先复核范围与 [notes.mjs](notes.mjs)，再用 `lake env node check.mjs --record` 更新记录。网站构建只读取核验记录，未安装 Lean 也可运行。

## 阅读界面和扩展

在论文页、结果矩阵或 Galaxy 选中定理后，先读当前版本的 Lean 代码。带有多条声明的版本会区分完整证明和辅助步骤。展开 **Earlier Lean version** 可查看本目录的历史引理及其完整模块。完整网页构建后，从仓库根目录运行 `node --test lean/test.mjs` 检查绑定和源码切片。

[公开项目检索](PRIOR_ART.md)列出了已有关联证明和检索边界。[扩展包](extended/README.md)独立使用 Lean 4.37.0，提供 PaperLib、Tau Ceti、PDEAtlas 和 SymLean 的对接草稿。扩展包未合编，不属于主包的检查记录。
