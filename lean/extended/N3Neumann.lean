import PDE.Analysis.Variational.LaxMilgram
import Mathlib.Analysis.InnerProductSpace.LinearMap

/-!
N3-t3-3@1 · 2017 年版第 287 页 · 未编译草稿

固定 δ，E 拟取零均值能量空间 Sδ，H 拟取 L²₀(0,1)，J 是自然嵌入。
先在 E 中求解，再回到 H 估计算子范数。具体核、空间完备性和
Lemma 3.2 的一致 Poincaré 不等式均需另证。
-/

open PDE.Analysis.Variational
open scoped InnerProductSpace

namespace NonlocalExtended.N3

variable {E H : Type*}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- 载荷来自 H 的内积，右端为 v ↦ ⟪f, J v⟫。 -/
noncomputable def load (J : E →L[ℝ] H) : H →L[ℝ] StrongDual ℝ E :=
  ContinuousLinearMap.toSesqForm J

/-- PDEAtlas 给出弱解的存在唯一性和带显式常数的能量范数界。 -/
theorem weakSolutionBound (B : E →L[ℝ] E →L[ℝ] ℝ) (hB : IsCoercive B)
    (ℓ : StrongDual ℝ E) {c : ℝ} (hc : 0 < c)
    (hcoer : ∀ v, c * ‖v‖ * ‖v‖ ≤ B v v) :
    (∃! u, IsWeakSolution B ℓ u) ∧ ‖solve B hB ℓ‖ ≤ ‖ℓ‖ / c :=
  ⟨IsWeakSolution.existsUnique B hB ℓ, solve.norm_le_div B hB c hc hcoer ℓ⟩

/-- H 上的弱解算子。还需把具体非局部算子的逆与此映射认同。 -/
noncomputable def solutionMap (J : E →L[ℝ] H)
    (B : E →L[ℝ] E →L[ℝ] ℝ) (hB : IsCoercive B) : H →L[ℝ] H :=
  J.comp ((solveCLM B hB).comp (load J))

/-- 若每个 δ 共用同一 Poincaré 常数 C，H 上的界也共用 C。 -/
theorem solutionMapNorm (J : E →L[ℝ] H)
    (B : E →L[ℝ] E →L[ℝ] ℝ) (hB : IsCoercive B)
    {C : ℝ} (hC : 0 ≤ C) (hP : ∀ v, ‖J v‖ ^ 2 ≤ C * B v v) :
    ‖solutionMap J B hB‖ ≤ C := by
  refine ContinuousLinearMap.opNorm_le_bound _ hC ?_
  intro f
  let u := solveCLM B hB (load J f)
  change ‖J u‖ ≤ C * ‖f‖
  -- 以解自身为测试函数。所有 δ 依赖都留在 B、E 和 J 中。
  have hu : B u u = ⟪f, J u⟫_ℝ := solveCLM.isWeakSolution B hB (load J f) u
  by_cases hzero : J u = 0
  · rw [hzero, norm_zero]
    exact mul_nonneg hC (norm_nonneg f)
  rw [← mul_le_mul_iff_of_pos_right (norm_pos_iff.mpr hzero)]
  calc
    ‖J u‖ * ‖J u‖ = ‖J u‖ ^ 2 := (sq _).symm
    _ ≤ C * B u u := hP u
    _ = C * ⟪f, J u⟫_ℝ := by rw [hu]
    _ ≤ C * (‖f‖ * ‖J u‖) := mul_le_mul_of_nonneg_left (real_inner_le_norm _ _) hC
    _ = C * ‖f‖ * ‖J u‖ := (mul_assoc _ _ _).symm

#print axioms weakSolutionBound
#print axioms solutionMapNorm

end NonlocalExtended.N3
