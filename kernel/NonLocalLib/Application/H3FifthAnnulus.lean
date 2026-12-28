module

public import NonLocalLib.Application.H3FifthScaling

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# H3 · Extending polynomial bounds from a compact annulus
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

theorem Scales.annulus [ProperSpace V] [Nontrivial V] (h : Scales F) (hB : 1 < B) :
    ∃ m M : ℝ, 0 < m ∧ 0 < M ∧ ∀ x, 1 ≤ ‖x‖ → ‖x‖ ≤ B → m ≤ F x ∧ F x ≤ M := by
  let S := Metric.closedBall (0:V) B ∩ {x : V | 1 ≤ ‖x‖}
  have hk : IsCompact S := (isCompact_closedBall (0:V) B).inter_right
    (isClosed_le continuous_const continuous_norm)
  obtain ⟨w,hw⟩ := exists_norm_eq V zero_le_one
  have hn : S.Nonempty := ⟨w,by simpa [Metric.mem_closedBall,hw] using hB.le,hw.ge⟩
  obtain ⟨y,hy,hlo⟩ := hk.exists_isMinOn hn h.continuous.continuousOn
  obtain ⟨z,hz,hhi⟩ := hk.exists_isMaxOn hn h.continuous.continuousOn
  have hp (x : V) (hx : x ∈ S) : 0 < F x :=
    h.positive x (norm_pos_iff.mp (zero_lt_one.trans_le hx.2))
  refine ⟨F y,F z,hp y hy,hp z hz,?_⟩
  intro x h₁ h₂
  have hx : x ∈ S := ⟨by simpa [Metric.mem_closedBall] using h₂,h₁⟩
  exact ⟨hlo hx,hhi hx⟩

theorem Reduction.move (h : Reduction F T B q) (hb : 0 < b) (hp : 0 < p)
    (cb : B^b = q) (cp : (2:ℝ)^p = q)
    {m M : ℝ} (hm : 0 < m) (hM : 0 < M) (x : V)
    (hy : m*‖T x‖^b ≤ F (T x) ∧ F (T x) ≤ M*‖T x‖^p) :
    m*‖x‖^b ≤ F x ∧ F x ≤ M*‖x‖^p := by
  have hB := one_pos.trans h.large
  have hq := one_pos.trans h.step
  have hlo := Real.rpow_le_rpow (norm_nonneg _) (h.lower x) hb.le
  have hhi := Real.rpow_le_rpow (by positivity) (h.contract x) hp.le
  rw [Real.mul_rpow hB.le (norm_nonneg _),cb] at hlo
  rw [Real.mul_rpow (by norm_num) (norm_nonneg _),cp] at hhi
  rw [h.law]
  constructor
  · refine (mul_le_mul_of_nonneg_left hlo hm.le).trans ?_
    rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_left hy.1 hq.le
  refine (mul_le_mul_of_nonneg_left hy.2 hq.le).trans ?_
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left hhi hM.le

theorem Reduction.extend (h : Reduction F T B q) (hb : 0 < b) (hp : 0 < p)
    (cb : B^b = q) (cp : (2:ℝ)^p = q) {m M : ℝ} (hm : 0 < m) (hM : 0 < M)
    (base : ∀ x, 1 ≤ ‖x‖ → ‖x‖ ≤ B → m*‖x‖^b ≤ F x ∧ F x ≤ M*‖x‖^p)
    (n : ℕ) (x : V) (hx : 1 ≤ ‖x‖) (hu : ‖x‖ ≤ 2^n) :
    m*‖x‖^b ≤ F x ∧ F x ≤ M*‖x‖^p := by
  induction n generalizing x with
  | zero =>
    rw [pow_zero] at hu
    exact base x hx (hu.trans h.large.le)
  | succ n ih =>
    by_cases h₁ : ‖x‖ ≤ B
    · exact base x hx h₁
    have hl : 1 ≤ ‖T x‖ := by
      by_contra! hn
      have hh := mul_lt_mul_of_pos_left hn (one_pos.trans h.large)
      rw [mul_one] at hh
      exact h₁ ((h.lower x).trans hh.le)
    rw [pow_succ] at hu
    exact h.move hb hp cb cp hm hM x (ih _ hl (by linarith [h.contract x]))

#print axioms Reduction.extend

end Orbit

end NonLocalLib.Application.H3Fifth
