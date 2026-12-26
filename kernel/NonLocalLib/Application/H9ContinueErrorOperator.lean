module

public import NonLocalLib.Application.H9ContinueErrorScale
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# H9 · Uniform resolvents on compact sectors and outside the spectral radius

For a bounded operator we prove the exterior resolvent estimate
directly from its graph. In particular, the CFL case does not
require a norm estimate from a distance to the spectrum.
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.H9Continue
open Complex Finset
open scoped Real

open Set Filter Topology

variable {k m n j : ℕ} {α β ρ τ δ R θ φ r x C : ℝ} {z d : ℂ} {cfl : Prop}

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  {M : Submodule ℂ (E × E)} {A : E →L[ℂ] E} {a : ℝ}

/-- Equation (3), including the existence of the inverse. -/
def sectorial (M : Submodule ℂ (E × E)) : Prop :=
  ∀ φ : ℝ, Real.pi/2 < φ → φ < Real.pi →
    ∃ C : ℝ, 0 < C ∧ ∀ s : ℂ, s ≠ 0 → |arg s| < φ →
      hasInverse M s ∧ ‖inverseAt M s‖ * ‖s‖ ≤ C

theorem compact_angle {D : Set ℂ} (hc : IsCompact D) (hs : D ⊆ slitPlane) :
    ∃ φ : ℝ, Real.pi/2 < φ ∧ φ < Real.pi ∧ ∀ z ∈ D, |arg z| < φ := by
  have hp := half_lt_self Real.pi_pos
  rcases D.eq_empty_or_nonempty with he|he
  · obtain ⟨φ,h₁,h₂⟩ := exists_between hp
    exact ⟨φ,h₁,h₂,by simp [he]⟩
  obtain ⟨z,hz,hmax⟩ := hc.exists_isMaxOn he (continuousOn_arg.mono hs).abs
  have harg : |arg z| < Real.pi := abs_lt.mpr ⟨neg_pi_lt_arg _,
    (arg_le_pi z).lt_of_ne ((mem_slitPlane_iff_arg.mp (hs hz)).1)⟩
  obtain ⟨φ,h₁,h₂⟩ := exists_between (max_lt hp harg)
  exact ⟨φ,(max_lt_iff.mp h₁).1,h₂,
    fun w hw => (hmax hw).trans_lt (max_lt_iff.mp h₁).2⟩

theorem sectorial.compact (h : sectorial M) {D : Set ℂ} (hc : IsCompact D) (hs : D ⊆ slitPlane) :
    ∃ C : ℝ, 0 < C ∧ ∀ z ∈ D, ∀ r : ℝ, 0 < r →
      hasInverse M ((r:ℂ)*z) ∧ ‖inverseAt M ((r:ℂ)*z)‖ * ‖(r:ℂ)*z‖ ≤ C := by
  obtain ⟨φ,h₁,h₂,ha⟩ := compact_angle hc hs
  obtain ⟨C,hC,hQ⟩ := h _ h₁ h₂
  exact ⟨C,hC,fun z hz r hr =>
    hQ _ (mul_ne_zero (ofReal_ne_zero.mpr hr.ne') (slitPlane_ne_zero (hs hz)))
      (by rw [arg_ofReal_mul hr]; exact ha _ hz)⟩

theorem sectorial.slit (h : sectorial M) (z : ℂ) (hz : z ∈ slitPlane) : hasInverse M z := by
  obtain ⟨_,_,hh⟩ := h.compact (isCompact_singleton (x := z)) (singleton_subset_iff.mpr hz)
  simpa using (hh z (mem_singleton _) 1 zero_lt_one).1

theorem represents.norm_resolvent [CompleteSpace E] (h : represents M A) (hz : ‖A‖ < ‖z‖) :
    ‖inverseAt M z‖ ≤ (‖z‖ - ‖A‖)⁻¹ := by
  have hp := sub_pos.mpr hz
  refine (inverseAt M z).opNorm_le_bound (inv_nonneg.mpr hp.le) (fun x => ?_)
  rw [← div_eq_inv_mul,le_div_iff₀ hp]
  have he := (h _ _).mp ((h.exterior hz).spec.right x)
  have ht := norm_sub_norm_le (z • inverseAt M z x) x
  rw [he,norm_smul] at ht
  linarith only [ht,A.le_opNorm (inverseAt M z x)]

theorem represents.bound [CompleteSpace E] (h : represents M A)
    (hz : z ≠ 0) (hr : a < 1) (ha : ‖A‖ ≤ a * ‖z‖) :
    hasInverse M z ∧ ‖inverseAt M z‖ * ‖z‖ ≤ (1-a)⁻¹ := by
  have hp := norm_pos_iff.mpr hz
  have hh := ha.trans_lt (mul_lt_of_lt_one_left hp hr)
  refine ⟨h.exterior hh,(mul_le_mul_of_nonneg_right (h.norm_resolvent hh) hp.le).trans ?_⟩
  rw [← div_eq_inv_mul,div_le_iff₀ (sub_pos.mpr hh),← div_eq_inv_mul,
    le_div_iff₀ (sub_pos.mpr hr)]
  linarith only [ha]

theorem inverse_difference {P Q : E →L[ℂ] E}
    (hp : Resolvent (graph M) z P) (hq : Resolvent (graph M) d Q) :
    P - Q = (d-z) • (P * Q) := by
  apply ContinuousLinearMap.ext
  intro x
  have he := hp.identity hq x
  rw [shift_apply,map_add,map_smul] at he
  change P x - Q x = (d-z) • P (Q x)
  rw [show P x - Q x = P x - (P x + (z-d) • P (Q x)) from congrArg (P x - ·) he.symm,
    ← neg_sub z d,neg_smul]
  abel

theorem difference_bound (hz : hasInverse M z) (hd : hasInverse M d) :
    ‖inverseAt M z - inverseAt M d‖ ≤ ‖z-d‖ * (‖inverseAt M z‖ * ‖inverseAt M d‖) := by
  rw [inverse_difference hz.spec hd.spec,norm_smul,norm_sub_rev d z]
  exact mul_le_mul_of_nonneg_left (norm_mul_le _ _) (norm_nonneg _)

#print axioms represents.bound

end NonLocalLib.Application.H9Continue
