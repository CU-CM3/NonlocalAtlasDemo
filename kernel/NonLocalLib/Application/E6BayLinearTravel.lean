module

public import NonLocalLib.Application.E6BayLinearStep
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Sum earlier increments to control the linear evolution on a strip
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.E6Cylinder.Trajectories.Dirichlet
open MeasureTheory Filter Topology Set Metric
open Real
open scoped ENNReal NNReal Classical BigOperators

open E6Continue E6Mild E6StepMoment E6EulerGrid E6EulerContinuity
open NonLocalLib.Kernel ImplicitFlow ContractiveExtension
open scoped RealInnerProductSpace
variable {X : Type*} [MeasurableSpace X] {ν : Measure X} [IsFiniteMeasure ν]
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {T : H →L[ℝ] Base ν} {J : Resolver ν} {Z : ℝ → bounded ν → H}
    {U : ℝ≥0 → bounded ν → bounded ν} {m h c B : ℝ} {hm : 0 < m}
    {P G : H} {f u v : bounded ν} {s : ℝ≥0}

variable {R : Flow (bounded ν)} {w : ℝ → Lp ℝ 1 ν} {a t r : ℝ}

omit [IsFiniteMeasure ν] in
theorem Restart.later_distance (hr : Restart R w) (ha : 0 < a) (ht : a ≤ t) (hh : 0 < h) :
    dist (w (t+h)) (w t) ≤ dist (w (a+h)) (w a) := by
  rcases ht.eq_or_lt with he|he
  · subst t
    exact le_rfl
  have h₀ := hr.shift _ (add_pos ha hh) (t+h) (add_lt_add_left he h)
  rw [add_sub_add_right_eq_sub] at h₀
  rw [← h₀,← hr.shift a ha t he]
  exact R.nonexpansive _ _ _

theorem Restart.past (hr : Restart R w) (ha : 0 < a) {D : ℝ → ℝ}
    (hc : Control ν a (fun t => zed 1 (w t)) D)
    (hh : 0 < h) (k : ℕ) (ht : ∀ i : ℕ, i < k → a+i*h ≤ t) :
    (k:ℝ) * (2 * dist (w (t+h)) (w t)) ≤
      D a - D (a+k*h) + (k:ℝ) * (h * ν.real univ) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hv := ih (fun i hi => ht i (Nat.lt_succ_of_lt hi))
    have hp : a ≤ a+(k:ℝ)*h := le_add_of_nonneg_right (by positivity)
    have hd := hr.later_distance (ha.trans_le hp) (ht k (Nat.lt_succ_self k)) hh
    have hs := linear_step hc hp hh
    rw [Nat.cast_succ,show a+((k:ℝ)+1)*h = a+k*h+h by ring]
    linarith only [hv,hd,hs]

theorem Restart.linear (hr : Restart R w) (ha : 0 < a) {D : ℝ → ℝ}
    (hc : Control ν a (fun t => zed 1 (w t)) D)
    (ht : 2*a ≤ t) (hh : 0 < h) :
    dist (w (t+h)) (w t) ≤ (D a / a + ν.real univ) * h := by
  let k := ⌊a/h⌋₊ + 1
  have hk : 0 < (k:ℝ) := by unfold k; positivity
  have hs : a ≤ k*h := by
    rw [← div_le_iff₀ hh]
    unfold k
    rw [Nat.cast_add,Nat.cast_one]
    exact (Nat.lt_floor_add_one _).le
  have hx : ∀ i : ℕ, i < k → a+i*h ≤ t := by
    intro i hi
    have h₁ : (i:ℝ) ≤ a/h :=
      (Nat.cast_le.mpr (Nat.le_of_lt_succ hi)).trans (Nat.floor_le (by positivity))
    linarith only [(le_div_iff₀ hh).mp h₁,ht]
  have h₁ := hr.past ha hc hh k hx
  have h₂ := hc.positive _ (le_add_of_nonneg_right (mul_nonneg hk.le hh.le) : a ≤ a+k*h)
  have h₃ : D a ≤ D a / a * (k*h) := by
    exact (div_mul_cancel₀ _ ha.ne').symm.le.trans
      (mul_le_mul_of_nonneg_left hs (div_nonneg (hc.positive a le_rfl) ha.le))
  apply le_of_mul_le_mul_left _ hk
  linarith only [h₁,h₂,h₃,mul_nonneg hk.le (dist_nonneg (x := w (t+h)) (y := w t))]

end NonLocalLib.Application.E6Cylinder.Trajectories.Dirichlet
