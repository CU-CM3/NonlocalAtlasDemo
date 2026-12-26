module

public import NonLocalLib.Application.H9ContinueErrorScheme
import all NonLocalLib.Application.H9Generating
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# H9 · A triangular integral identity for Banach-valued L¹ data
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.H9Continue
open Complex Finset
open scoped Real

open Set Filter Topology MeasureTheory
open NonLocalLib.Kernel.SectorIntegral

variable {k m n j : ℕ} {α β ρ τ δ R θ φ r t q a C : ℝ} {z d : ℂ} {cfl : Prop}
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {F G : ℂ → E}

variable {M : Submodule ℂ (E × E)} {p T y s : ℝ}

variable [CompleteSpace E] {D : ℝ → E} {f : ℝ → ℂ}

/-- Fubini on 0 < r < s < t. Neither of the integrable factors
needs a pointwise derivative. -/
theorem triangular_exchange (hf : IntegrableOn f (Ioo 0 t))
    (hD : IntegrableOn D (Ioo 0 t)) :
    (∫ s in Ioo 0 t, f s • ∫ r in Ioo 0 s, D r) =
    ∫ r in Ioo 0 t, (∫ s in Ioo r t, f s) • D r := by
  let F := fun s r => if r < s then f s • D r else 0
  let S := {p : ℝ × ℝ | p.2 < p.1}
  have hi : Integrable (Function.uncurry F)
      ((volume.restrict (Ioo 0 t)).prod (volume.restrict (Ioo 0 t))) := by
    have he : Function.uncurry F = S.indicator (fun p => f p.1 • D p.2) := by
      funext p
      by_cases h : p.2 < p.1
      · rw [indicator_of_mem (show p ∈ S from h)]
        exact ite_eq_left h
      rw [indicator_of_notMem (show p ∉ S from h)]
      exact ite_eq_right h
    rw [he]
    exact (Integrable.smul_prod hf hD).indicator (measurableSet_lt measurable_snd measurable_fst)
  refine Eq.trans ?_ ((integral_integral_swap (f := F) hi).trans ?_)
  · apply setIntegral_congr_fun measurableSet_Ioo
    intro s hs
    have he : F s = (Iio s).indicator (fun r => f s • D r) := by
      funext r
      by_cases h : r < s
      · rw [indicator_of_mem (show r ∈ Iio s from h)]
        exact ite_eq_left h
      rw [indicator_of_notMem (show r ∉ Iio s from h)]
      exact ite_eq_right h
    dsimp only
    rw [he,setIntegral_indicator measurableSet_Iio,Ioo_inter_Iio,min_eq_right hs.2.le,
      integral_smul]
  · apply setIntegral_congr_fun measurableSet_Ioo
    intro r hr
    have he : (fun s => F s r) = (Ioi r).indicator (fun s => f s • D r) := by
      funext s
      by_cases h : r < s
      · rw [indicator_of_mem (show s ∈ Ioi r from h)]
        exact ite_eq_left h
      rw [indicator_of_notMem (show s ∉ Ioi r from h)]
      exact ite_eq_right h
    dsimp only
    rw [he,setIntegral_indicator measurableSet_Ioi,Ioo_inter_Ioi,max_eq_right hr.1.le,
      integral_smul_const]

theorem divided_integral (j : ℕ) (hr : r ≤ t) :
    (∫ s in Ioo r t, divided j (t-s)) = divided (j+1) (t-r) := by
  have hc : Continuous (fun s => divided (j+1) (t-s)) :=
    (divided_cont (j+1)).comp (continuous_const.sub continuous_id)
  have hi : Continuous (fun s => -divided j (t-s)) :=
    ((divided_cont _).comp (continuous_const.sub continuous_id)).neg
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le (f' := fun s =>
    -divided j (t-s)) hr hc.continuousOn (fun s _ => divided_deriv j t s)
    (hi.intervalIntegrable _ _)
  rw [intervalIntegral.integral_of_le hr,integral_Ioc_eq_integral_Ioo,integral_neg,
    sub_self,show divided (j+1) 0 = 0 by simp [divided],zero_sub,neg_inj] at he
  exact he

#print axioms triangular_exchange

end NonLocalLib.Application.H9Continue
