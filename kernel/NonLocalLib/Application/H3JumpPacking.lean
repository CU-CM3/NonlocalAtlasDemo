module

public import NonLocalLib.Application.H3JumpBlock
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# H3 · Short-block probabilities are at most linear in block length

Repeat a fixed block up to a horizon on which the maximal excursion
probability is at most one half. On each repetition, the paths that
have not yet left the ball supply at least half of the block tail.
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.H3.Jump

open MeasureTheory Set Filter Topology
open scoped RealInnerProductSpace ENNReal
open NonLocalLib.Kernel NonLocalLib.Application.H3Fifth
open ProbabilityTheory Spatial LimitWalk Stopping

variable {Ω W E : Type*} [MeasurableSpace Ω] [MeasurableSpace W]
    {P : Measure Ω} {Q : Measure W} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
    [SecondCountableTopology E] {Y : ℕ → Ω → E} {B : ℝ → E ≃L[ℝ] E}
    {A : W → ℝ → E} {a δ ε η r T : ℝ} {k m n : ℕ} {F : E ≃L[ℝ] E}

namespace Sample
variable (p : Sample P Y)
include p

theorem packed (m : ℕ) (h : P.real (escape Y F a (m*k)) ≤ 1/2) :
    m * P.real (far Y F (2*a) k) ≤ 2 * P.real (escape Y F a (m*k)) := by
  induction m with
  | zero => simp [measureReal_nonneg]
  | succ m ih =>
    let D := {x : E | 2*a < ‖F x‖}
    have hD : MeasurableSet D := measurableSet_lt measurable_const F.continuous.measurable.norm
    let A := escape Y F a (m*k)
    let H := Aᶜ ∩ intervalBlock Y (m*k) k ⁻¹' D
    have hA := escape_past Y F a (m*k)
    have hm : MeasurableSet A := hA.measurable p.meas
    have he : P.real H = (1-P.real A) * P.real (far Y F (2*a) k) := by
      rw [← probReal_compl_eq_one_sub hm,measureReal_def,measureReal_def,measureReal_def,
        show P H = _ from hA.compl.event p.meas p.indep p.same k hD,ENNReal.toReal_mul]
      rfl
    have h₁ : Disjoint H A := disjoint_left.mpr fun _ hx ha => hx.1 ha
    have h₂ : A ⊆ escape Y F a ((m+1)*k) := by
      rintro ω ⟨i,hi,hf⟩
      exact ⟨i,hi.trans (Nat.mul_le_mul_right _ (Nat.le_succ _)),hf⟩
    have h₃ : H ∪ A ⊆ escape Y F a ((m+1)*k) := by
      apply union_subset _ h₂
      rintro ω ⟨hω,he'⟩
      rw [Nat.succ_mul]
      refine ⟨_,le_rfl,?_⟩
      have hx : ‖F (walk Y (m*k) ω)‖ ≤ a :=
        le_of_not_gt fun gt => hω ⟨_,le_rfl,gt⟩
      change 2*a < ‖F (intervalBlock Y (m*k) k ω)‖ at he'
      have eq := walk_diff (Nat.le_add_right (m*k) k) Y ω
      rw [Nat.add_sub_cancel_left] at eq
      rw [← eq,map_sub] at he'
      linarith [norm_sub_le (F (walk Y (m*k+k) ω)) (F (walk Y (m*k) ω))]
    have h₄ := measureReal_mono (μ := P) h₃
    rw [measureReal_union h₁ hm,he] at h₄
    have hl : P.real A ≤ 1/2 := (measureReal_mono h₂).trans h
    have hs := ih hl
    change (m:ℝ)*_ ≤ 2*P.real A at hs
    rw [Nat.cast_succ]
    nlinarith [mul_le_mul_of_nonneg_right hl (show 0 ≤ P.real (far Y F (2*a) k) from
      measureReal_nonneg)]

theorem linear (ha : 0 ≤ a) (hr : 0 < r)
    (hh : ∀ n : ℕ, (n:ℝ) ≤ r → P.real (escape Y F a n) ≤ 1/2) (k : ℕ) :
    P.real (far Y F (2*a) k) ≤ 2*((k:ℝ)/r) := by
  rcases Nat.eq_zero_or_pos k with rfl|hk
  · have hz : far Y F (2*a) 0 = ∅ := by simp [far,walk,not_lt.mpr (mul_nonneg zero_le_two ha)]
    simp [hz]
  have hk' : (0:ℝ) < k := by exact_mod_cast hk
  let m := ⌊r/k⌋₊
  have h₀ := Nat.floor_le (div_pos hr hk').le
  have h₁ : ((m*k:ℕ):ℝ) ≤ r := by
    rw [Nat.cast_mul]
    exact (le_div_iff₀ hk').mp h₀
  have h₂ : r < ((m:ℝ)+1)*k := (div_lt_iff₀ hk').mp (Nat.lt_floor_add_one (r/k))
  have he := p.packed m (hh _ h₁)
  let q := P.real (far Y F (2*a) k)
  have hq : (m:ℝ)*q ≤ 1 := he.trans (by linarith [hh _ h₁])
  have hq' : q ≤ 1 := measureReal_le_one
  have hq₀ : 0 ≤ q := measureReal_nonneg
  rw [← mul_div_assoc,le_div_iff₀ hr]
  change q*r ≤ _
  refine (mul_le_mul_of_nonneg_left h₂.le hq₀).trans ?_
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (by linarith) hk'.le

#print axioms linear
end Sample

end NonLocalLib.Application.H3.Jump
