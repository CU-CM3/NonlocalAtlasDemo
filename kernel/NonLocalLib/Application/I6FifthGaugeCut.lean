module

public import NonLocalLib.Application.I6FifthLipschitz
public import NonLocalLib.Application.I6FifthTransition
public import NonLocalLib.Application.I6FifthGauge
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Smooth cutoffs for a convex body in normalized coordinates
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.I6.Graded.Fifth
open MeasureTheory Filter Topology Set Metric
open scoped ENNReal NNReal RealInnerProductSpace
open H7Continue Reference
variable {d N : ℕ} {h C A ρ : ℝ}
    {ι σ : Type*} [Fintype ι] [DecidableEq ι]
    {T : Board d h C N ι σ}

namespace Hub
variable (P : Hub T)

open Real
variable {δ K M : ℝ}

theorem first_bound : ∃ M ≥ (0:ℝ), ∀ t, ‖deriv χ t‖ ≤ M := by
  obtain ⟨M,hM,h⟩ := cutoff_coefficient
  refine ⟨M,hM,fun t => ?_⟩
  rcases lt_or_ge t 0 with ht|ht
  · rw [(cutoff_zero ht).2.1,norm_zero]
    exact hM
  exact (le_mul_of_one_le_right (norm_nonneg _) (by
    rw [abs_of_nonneg (by positivity)]
    exact le_add_of_nonneg_left ht)).trans (h t)

theorem mask_bound (f : Field d) (hδ : 0 < δ)
    (hf : ∀ x, ‖f.grad x‖ ≤ K) (hM : ∀ t, ‖deriv χ t‖ ≤ M) (x : Plane d) :
    mask (cutoff (8/δ) f) δ x ≤ 1 + (8*M*K)^2 := by
  let t := rampArg (8/δ) f x
  have h₀ : 0 ≤ χ t := smoothTransition.nonneg t
  have h₁ : χ t ≤ 1 := smoothTransition.le_one t
  have h₂ : δ * ‖(cutoff (8/δ) f).grad x‖ ≤ 8*M*K := by
    change δ * ‖deriv χ t • ((8/δ) • f.grad x)‖ ≤ _
    rw [norm_smul,norm_smul,Real.norm_of_nonneg (show 0 ≤ 8/δ by positivity)]
    apply (mul_le_mul_of_nonneg_left (mul_le_mul (hM t)
      (mul_le_mul_of_nonneg_left (hf x) (by positivity : 0 ≤ 8/δ)) (by positivity)
      ((norm_nonneg _).trans (hM t))) hδ.le).trans_eq
    field_simp
  unfold mask
  rw [← mul_pow]
  apply add_le_add _ (pow_le_pow_left₀ (by positivity) h₂ 2)
  change (1-χ t)^2 ≤ 1
  nlinarith only [mul_nonneg h₀ (sub_nonneg.mpr h₁),h₀]

theorem core_support (f : Field d) (hδ : 0 < δ)
    (hf : ∀ x, dist (f.u x) (1-P.radius x) ≤ δ/16) :
    tsupport (cutoff (8/δ) f).u ⊆ interior (body T) := by
  refine (closure_minimal (t := {x | 0 ≤ rampArg (8/δ) f x}) ?_
    (isClosed_le continuous_const (ramp_cont _ _))).trans ?_
  · intro x hx
    exact le_of_not_gt fun h => hx (cutoff_zero h).1
  intro x hx
  rw [← P.inner_mem]
  change 0 ≤ 8/δ * f.u x - 1 at hx
  rw [div_mul_eq_mul_div,sub_nonneg,le_div_iff₀ hδ] at hx
  have ha := hf x
  rw [Real.dist_eq,abs_le] at ha
  linarith only [hδ,hx,ha.2]

theorem core_flat (f : Field d) (hδ : 0 < δ)
    (hf : ∀ x, dist (f.u x) (1-P.radius x) ≤ δ/16)
    {x : Plane d} (hx : P.radius x ≤ 1-δ/2) :
    mask (cutoff (8/δ) f) δ x = 0 := by
  have ha := hf x
  rw [Real.dist_eq,abs_le] at ha
  have ht : 1 < rampArg (8/δ) f x := by
    rw [rampArg,div_mul_eq_mul_div,lt_sub_iff_add_lt,lt_div_iff₀ hδ]
    linarith only [hδ,hx,ha.1]
  simp [mask,cutoff,(cutoff_one ht).1,(cutoff_one ht).2]

#print axioms mask_bound
#print axioms core_support
#print axioms core_flat

end Hub

end NonLocalLib.Application.I6.Graded.Fifth
