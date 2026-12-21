import CAS

/-!
N3-interior-demo@1 · 由 2017 年版式 (24)、(27) 引出的项目例子 · 未编译草稿

令 t = s/δ。取完整对称邻域，一维常数核的二阶矩归一为
∫ t ∈ [-1,1], (3/2) t² dt。离散式采用 demo 的半区间 8 个中点。
-/

namespace NonlocalExtended.Moments

/-- 用 SymLean 检查连续归一化。 -/
theorem continuousMoment : (∫ t in (-1 : ℝ)..1, (3 / 2) * t ^ 2) = 1 := by
  cas

/-- 以 t = (j + 1/2) / 8 为正半轴中点。权重 3/8 包含负半轴贡献。 -/
theorem midpointDefect :
    (∫ t in (-1 : ℝ)..1, (3 / 2) * t ^ 2) -
      (3 / 8) * ∑ j ∈ Finset.range 8, (((j : ℝ) + 1 / 2) / 8) ^ 2 = 1 / 256 := by
  rw [continuousMoment]
  norm_num [Finset.sum_range_succ]

/-- 每对对称采样点对二次函数只留下二阶矩。 -/
theorem quadraticPair (x s : ℝ) :
    (x + s) ^ 2 + (x - s) ^ 2 - 2 * x ^ 2 = 2 * s ^ 2 := by
  cas

#print axioms continuousMoment
#print axioms midpointDefect
#print axioms quadraticPair

end NonlocalExtended.Moments
