module

public import NonLocalLib.Application.F5ScaleWindow
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# A translated Harnack alternative from the original perimeter minimization
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.F5.FlatScale
open MeasureTheory Filter Topology Set Metric
open NonLocalLib.Application.F5Density Blowup Curvature
open scoped ENNReal NNReal RealInnerProductSpace Pointwise Classical

variable {n : ℕ} {s α r R a b c d t l ρ δ : ℝ} {E Ω F : Set (Space n)}
    {e x y z p q : Space n} {i j k m : ℕ}
local notation "X" => Space n
local notation "vol" => (volume : Measure (Space n))
local notation "π₂" => Measure.prod vol vol


variable [NeZero n]

-- claim: F5-t6-8@1
/-- The translated alternative used in the compactness argument for
Theorem 6.8. The common shrink factor and the initial width are chosen
before the number of iterations. Only the point in the sequence past
which the estimate holds can depend on that number. -/
theorem harnack (hs : 0 < s) (hs' : s < 1) (ha : 0 < α) (ha' : α < s) :
    HarnackInput n s α := by
  intro A k v hk hm hv l
  let L := firstC ((2:ℝ)^l) α
  let B := (1+tilt α)*((2:ℝ)^l)^(1+α)
  have hL : 2 ≤ L := firstC_two (by positivity) _
  obtain ⟨δ,ρ,P⟩ := tune (n:=n) hs hs' hL α
  have hb : 1 ≤ B :=
    one_le_mul_of_one_le_of_one_le (le_add_of_nonneg_right (tilt_pos ha).le)
      (Real.one_le_rpow (one_le_pow₀ (by norm_num)) (by linarith))
  have hb' := zero_lt_one.trans_le hb
  have hp := P.pos
  have hh := shrinkage_pos P.interval
  have inside (p : ℕ) : ∀ᶠ j in atTop, ∀ x : X, ‖x‖+1 < 2^l →
      ball x (ρ^p) ⊆ ball 0 ((2:ℝ)^k j) := by
    filter_upwards [hk.eventually (eventually_ge_atTop l)] with j hj
    intro x hx y hy
    apply mem_ball_zero_iff.mpr
    have h₁ := dist_triangle y x 0
    rw [dist_zero_right,dist_zero_right] at h₁
    have h₂ := pow_le_one₀ hp.le P.interval.2.le (n:=p)
    have h₃ := pow_le_pow_right₀ (by norm_num : (1:ℝ)≤2) hj
    linarith only [h₁,h₂,h₃,hx,mem_ball.mp hy]
  have small (p : ℕ) : ∀ᶠ j in atTop, Small α (B*shrinkage ρ^p) (ρ^p) ρ δ (k j) :=
    eventually_small hk ha (by positivity) hp P.threshold _
  have ever (p : ℕ) : ∀ᶠ j in atTop, ∀ x ∈ edge (A j), ‖x‖+1 < 2^l →
      Window (A j) x (v j) (k j) α L (ρ^p) (B*shrinkage ρ^p) := by
    induction p with
    | zero =>
      filter_upwards [bound_dyadic hs hs' ha hk hm hv l] with j hj
      intro x hx ht
      rw [pow_zero,pow_zero,mul_one]
      refine ⟨first_history ha (hm j) (by linarith : ‖x‖ ≤ (2:ℝ)^l) hb,
        0,fun y hy h => ?_⟩
      rw [sub_zero]
      apply hj y hy
      rw [dist_eq_norm] at h
      linarith [norm_sub_norm_le y x]
    | succ p ih =>
      filter_upwards [ih,inside p,small p] with j hj hi ht
      intro x hx h
      rw [pow_succ,pow_succ,← mul_assoc]
      exact (hj x hx h).next P hs hs' ha ha' (by positivity) (by positivity)
        (hm j) (hi x h) (hv j).1 hx ht
  refine ⟨ρ,P.interval,B,le_rfl,fun p => ?_⟩
  filter_upwards [ever p,inside p,small p] with j hj hi ht
  intro x hx h c hc
  exact (hj x hx h).step P hs hs' ha' (by positivity) (by positivity)
    (hm j) (hi x h) (hv j).1 hx ht hc

#print axioms harnack

end NonLocalLib.Application.F5.FlatScale
