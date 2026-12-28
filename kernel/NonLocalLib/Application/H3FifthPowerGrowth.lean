module

public import NonLocalLib.Application.H3FifthAnnulus

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# H3 · Two-sided growth for positive homogeneous exponents
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.H3Fifth

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ENNReal
variable {Ω W I : Type*} [MeasurableSpace Ω] [MeasurableSpace W]
    {P : Measure Ω} {Q : Measure W} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    {β c t s r x u v δ ε : ℝ}
open Real
namespace Orbit
variable {z : ℂ} {g d : ℝ → ℝ} {a b h L R p : ℝ}

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {F : V → ℝ} {T : V ≃L[ℝ] V} {B q : ℝ}

-- claim: H3-t4-3@1
/-- Journal pp. 633–634. Derive (4.8) from positive continuous
log-modulus and operator scaling alone. The positive polynomial orders
are sufficient for the proof; no sharp spectral estimate is asserted. -/
theorem Scales.growth [ProperSpace V] [Nontrivial V] (h : Scales F) :
    ∃ m b M p : ℝ, 0 < m ∧ 0 < b ∧ 0 < M ∧ 0 < p ∧
      ∀ x, 1 ≤ ‖x‖ → m*‖x‖^b ≤ F x ∧ F x ≤ M*‖x‖^p := by
  obtain ⟨T,B,q,ht⟩ := h.reduction
  obtain ⟨m,M,hm,hM,he⟩ := h.annulus ht.large
  let b := Real.logb B q
  let p := Real.logb 2 q
  have hb : 0 < b := Real.logb_pos ht.large ht.step
  have hp : 0 < p := Real.logb_pos one_lt_two ht.step
  have hB := zero_lt_one.trans ht.large
  have hq := zero_lt_one.trans ht.step
  have cb : B^b = q := Real.rpow_logb hB ht.large.ne' hq
  have cp : (2:ℝ)^p = q := Real.rpow_logb zero_lt_two one_lt_two.ne' hq
  have h₁ := div_pos hm hq
  have base (x : V) (hx : 1 ≤ ‖x‖) (hu : ‖x‖ ≤ B) :
      m/q*‖x‖^b ≤ F x ∧ F x ≤ M*‖x‖^p := by
    obtain ⟨hl,hr⟩ := he x hx hu
    have hh := Real.rpow_le_rpow (norm_nonneg x) hu hb.le
    rw [cb] at hh
    constructor
    · refine (mul_le_mul_of_nonneg_left hh h₁.le).trans ?_
      rwa [div_mul_cancel₀ _ hq.ne']
    exact hr.trans (le_mul_of_one_le_right hM.le (Real.one_le_rpow hx hp.le))
  refine ⟨m/q,b,M,p,h₁,hb,hM,hp,?_⟩
  intro x hx
  obtain ⟨n,hn⟩ := pow_unbounded_of_one_lt ‖x‖ one_lt_two
  exact ht.extend hb hp cb cp h₁ hM base n x hx hn.le

namespace Scales
#print axioms growth
end Scales

theorem Scales.fast [ProperSpace V] [Nontrivial V] (h : Scales F) {φ : V → ℂ}
    (hf : ∀ x, ‖φ x‖ = exp (-F x)) : Fast φ := by
  obtain ⟨m,b,_,_,hm,hb,_,_,h₁⟩ := h.growth
  refine ⟨m,b,1,hm,hb,?_⟩
  intro x hx
  rw [hf,neg_mul,Real.exp_le_exp,neg_le_neg_iff]
  exact (h₁ x hx).1

#print axioms Scales.fast

end Orbit

end NonLocalLib.Application.H3Fifth
