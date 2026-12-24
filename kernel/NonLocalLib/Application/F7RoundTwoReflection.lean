module

public import NonLocalLib.Application.F7
public import Mathlib.Analysis.InnerProductSpace.Projection.Reflection
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

open MeasureTheory Filter Topology Set
open scoped RealInnerProductSpace NNReal ENNReal

noncomputable section

namespace NonLocalLib.Application.F7

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Reflection across the tangent hyperplane. -/
def mirror (e : E) := (ℝ ∙ e)ᗮ.reflection

def evenChart (e : E) (u : E → ℝ) (x : E) :=
  if 0 < ⟪e,x⟫ then u x else u (mirror e x)

theorem mirrorFormula {e : E} (he : ‖e‖ = 1) (x : E) :
    mirror e x = x - (2 * ⟪e,x⟫) • e := by
  rw [mirror,Submodule.reflection_orthogonal_apply,Submodule.reflection_singleton_apply,
    he,RCLike.ofReal_one,one_pow,div_one,neg_sub,mul_smul,two_smul,two_smul]

theorem mirrorDistance {e x y : E} (he : ‖e‖ = 1)
    (hx : 0 < ⟪e,x⟫) (hy : 0 < ⟪e,y⟫) :
    dist x y ≤ dist x (mirror e y) := by
  have h : dist x (mirror e y)^2 = dist x y ^ 2 + 4 * ⟪e,x⟫ * ⟪e,y⟫ := by
    rw [dist_eq_norm,dist_eq_norm,norm_sub_sq_real,norm_sub_sq_real,
      (mirror e).norm_map,mirrorFormula he,inner_sub_right,real_inner_smul_right,
      real_inner_comm x e]
    ring
  nlinarith [show 0 ≤ dist x (mirror e y) from dist_nonneg,mul_pos hx hy]

theorem folded {e x : E} (he : ‖e‖ = 1) (hx : 0 < ⟪e,x⟫) (u : E → ℝ) :
    evenChart e u x = u x ∧ evenChart e u (mirror e x) = u x := by
  have h : ¬ 0 < ⟪e,mirror e x⟫ := by
    rw [mirrorFormula he,inner_sub_right,real_inner_smul_right,real_inner_self_eq_norm_sq,he]
    linarith
  exact ⟨ite_eq_left hx,(ite_eq_right h).trans (congrArg u (Submodule.reflection_involutive _ _))⟩

def chartCost (p m : ℝ) (u : E → ℝ) (x y : E) :=
  ENNReal.ofReal (|u x - u y|^p / dist x y^m)

theorem crossCost (u : E → ℝ) {p m : ℝ} (hp : 0 < p) (hm : 0 ≤ m)
    {e x y : E} (he : ‖e‖ = 1) (hx : 0 < ⟪e,x⟫) (hy : 0 < ⟪e,y⟫) :
    chartCost p m (evenChart e u) x (mirror e y) ≤ chartCost p m u x y := by
  unfold chartCost
  rw [(folded he hx u).1,(folded he hy u).2]
  by_cases h : x = y
  · simp [h,Real.zero_rpow hp.ne']
  exact ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_left (by positivity)
    (Real.rpow_pos_of_pos (dist_pos.mpr h) _)
    (Real.rpow_le_rpow dist_nonneg (mirrorDistance he hx hy) hm))

variable [MeasurableSpace E] [BorelSpace E]

-- claim: F7-result-4@1
/-- Theorem 5.4, flat-chart reflection step. A patch with measure μ lies
in the positive half-space. Reflect it across the hyperplane and extend
evenly. The Lp mass doubles and the Gagliardo energy grows by at most
four, including both cross terms. Take m = n + sp. Flattening Lipschitz
patches, cutoffs and partition of unity remain outside this lemma. -/
theorem reflectPatch (u : E → ℝ) {p m : ℝ} (hp : 0 < p) (hm : 0 ≤ m)
    {e : E} (he : ‖e‖ = 1) (μ : Measure E) (hμ : ∀ᵐ x ∂μ, 0 < ⟪e,x⟫) :
    let ν := μ + μ.map (mirror e)
    let v := evenChart e u
    (∀ᵐ x ∂μ, v x = u x) ∧
    (∫⁻ x, ENNReal.ofReal (|v x|^p) ∂ν) = 2 * ∫⁻ x, ENNReal.ofReal (|u x|^p) ∂μ ∧
    (∫⁻ x, ∫⁻ y, chartCost p m v x y ∂ν ∂ν) ≤
      4 * ∫⁻ x, ∫⁻ y, chartCost p m u x y ∂μ ∂μ := by
  let R := mirror e
  have hb : MeasurableEmbedding R := R.toHomeomorph.measurableEmbedding
  have split (g : E → ℝ≥0∞) : (∫⁻ x, g x ∂(μ + μ.map R)) =
      (∫⁻ x, g x ∂μ) + ∫⁻ x, g (R x) ∂μ := by
    rw [lintegral_add_measure,hb.lintegral_map]
  dsimp only
  refine ⟨hμ.mono fun _ hx => (folded he hx u).1, ?_, ?_⟩
  · rw [split,two_mul]
    congr 1
    · apply lintegral_congr_ae
      filter_upwards [hμ] with x hx
      rw [(folded he hx u).1]
    · apply lintegral_congr_ae
      filter_upwards [hμ] with x hx
      rw [(folded he hx u).2]
  · rw [split,show (4:ℝ≥0∞) = 2+2 by norm_num,add_mul,← lintegral_const_mul' _ _ (by finiteness)]
    have hsym (v : E → ℝ) (x y : E) : chartCost p m v x y = chartCost p m v y x := by
      rw [chartCost,chartCost,abs_sub_comm,dist_comm]
    apply add_le_add
    · apply lintegral_mono_ae
      filter_upwards [hμ] with x hx
      rw [split,two_mul]
      apply add_le_add
      · apply lintegral_mono_ae
        filter_upwards [hμ] with y hy
        simp [chartCost,(folded he hx u).1,(folded he hy u).1]
      · exact lintegral_mono_ae (hμ.mono fun y hy => crossCost u hp hm he hx hy)
    · apply lintegral_mono_ae
      filter_upwards [hμ] with x hx
      rw [split,two_mul]
      apply add_le_add
      · apply lintegral_mono_ae
        filter_upwards [hμ] with y hy
        rw [hsym,hsym u]
        exact crossCost u hp hm he hy hx
      · apply lintegral_mono_ae
        filter_upwards [hμ] with y hy
        simp [R,chartCost,(folded he hx u).2,(folded he hy u).2]

#print axioms reflectPatch

end NonLocalLib.Application.F7
