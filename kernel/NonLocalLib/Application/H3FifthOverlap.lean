module

public import NonLocalLib.Application.H3FifthRatio
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Function.Egorov
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# H3 · An overlap estimate for two dilations of an exceptional set
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.H3Fifth

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ENNReal
variable {Ω W I : Type*} [MeasurableSpace Ω] [MeasurableSpace W]
    {P : Measure Ω} {Q : Measure W} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    {β c t s r x u v δ ε : ℝ}
namespace Variation
open Spatial
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {B : ℝ → E ≃L[ℝ] E} {K : ℝ → E →L[ℝ] E} {n m L : ℕ} {C d a : ℝ}

theorem overlap {S : Set ℝ} (hd : 0 < d)
    (hs : volume S ≤ ENNReal.ofReal (d/4)) (hr : 1 ≤ r) :
    ∃ t ∈ Icc (1:ℝ) (1+d), t ∉ S ∧ r*t ∉ S := by
  have hp := zero_lt_one.trans_le hr
  have h₁ : volume ((r*·) ⁻¹' S) ≤ volume S := by
    rw [Real.volume_preimage_mul_left hp.ne',abs_of_nonneg (inv_nonneg.mpr hp.le)]
    exact mul_le_of_le_one_left' (by simpa using inv_le_one_of_one_le₀ hr)
  by_contra! hn
  have h₂ : Icc (1:ℝ) (1+d) ⊆ S ∪ (r*·) ⁻¹' S := by
    intro t ht
    exact or_iff_not_imp_left.mpr (hn t ht)
  have h₃ := (measure_mono h₂).trans ((measure_union_le _ _).trans
    (add_le_add hs (h₁.trans hs)))
  rw [Real.volume_Icc,add_sub_cancel_left,← ENNReal.ofReal_add (by positivity) (by positivity)] at h₃
  exact (ENNReal.ofReal_lt_ofReal_iff hd).mpr (by linarith : d/4+d/4 < d) |>.not_ge h₃

/-- The pointwise ratio for the spatial norming matrices. -/
def atScale (B : ℝ → E ≃L[ℝ] E) (m : ℕ) (t : ℝ) : E →L[ℝ] E :=
  (B (t*m)).toContinuousLinearMap.comp (B m).symm.toContinuousLinearMap

def Matrices (B : ℝ → E ≃L[ℝ] E) :=
  @Measurable _ _ _ (borel (E →L[ℝ] E)) (fun r => (B r).toContinuousLinearMap)

structure Pointwise (B : ℝ → E ≃L[ℝ] E) (K : ℝ → E →L[ℝ] E) : Prop where
  meas : Matrices B
  convergence : ∀ t : ℝ, 1 ≤ t → Tendsto (fun m => atScale B m t) atTop (𝓝 (K t))
  continuous : ContinuousOn K (Ici 1)
  decay : Tendsto (fun n : ℕ => K n) atTop (𝓝 0)

theorem Pointwise.one (h : Pointwise B K) : K 1 = ContinuousLinearMap.id ℝ E := by
  apply tendsto_nhds_unique (h.convergence 1 le_rfl)
  apply tendsto_const_nhds.congr
  intro m
  ext x
  change x = B (1*(m:ℝ)) ((B m).symm x)
  rw [one_mul,ContinuousLinearEquiv.apply_symm_apply]

#print axioms overlap

end Variation

end NonLocalLib.Application.H3Fifth
