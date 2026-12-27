module

public import NonLocalLib.Application.E5ParabolicIntervals
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Control of both hostile tails after the one-sided reduction
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.E5Parabolic
open MeasureTheory Filter Topology Set Metric
open Module Real
open scoped ENNReal NNReal RealInnerProductSpace Classical ContDiff

open NonLocalLib.Kernel ImplicitFlow
open E6EulerSpatial E6EulerWeakStep
open E6Continue.Linear E6StepMoment
open E6MildTests E6Conservation E12Energy E5Tests
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] [Nontrivial E]
    {μ : Measure E} [μ.IsAddHaarMeasure] {x y z : E}
    {a b e j s t h k d c p m w l A B C D L M K H α β δ κ θ ε q r R : ℝ}
    {u v f g φ ψ : E → ℝ}
local notation "dim" => finrank ℝ E
local notation "α₁" => exponent E 1
local notation "bond" => jumps μ 1 c
variable {G P T : Energy (jumps μ 1 c)} {D₁ W₀ W₁ : E → ℝ}

variable {U V : ℕ → E → ℝ} {n i l₀ : ℕ} {τ : ℝ}

variable {b' t₀ t₁ α₀ ξ : ℝ}

theorem Band.recenter (hd : Reduction μ q ε δ) (hε : 0 < ε) (hr : 0 < R) (hA : 0 < A)
    (hv : Limited μ v) (hb : Band μ z R b A ε v) (hs : Side b A e j)
    (hI : ∀ᵐ x ∂μ, x ∈ ball z (R/4) → A*(ε/2)^q ≤ gap e j v x) :
    Band μ z (R/8) (ceiling b A δ j) ((1-δ)*A) ε v := by
  constructor
  · filter_upwards [hI,hb.inside] with x hx hx'
    intro hy
    apply hs.narrow (hx' (ball_subset_ball (by linarith : R/8 ≤ R) hy))
    rw [mul_comm]
    exact (mul_le_mul_of_nonneg_left hd.reach hA.le).trans
      (hx (ball_subset_ball (by linarith : R/8 ≤ R/4) hy))
  intro e' j' hs'
  obtain ⟨a,ha,h⟩ := hs'.previous hd.pos hA
  have hf := shift_burden hr (by positivity : 0 < R/8) (hv.gap a j') (hv.gap e' j')
    ((hb.gaps ha).mono fun _ hx h => (hx h).1) (mul_nonneg hd.pos.le hA.le)
    (Eventually.of_forall fun x => h (v x))
  exact hf.trans ((add_le_add (hb.tails ha) le_rfl).trans (hd.close_tails hε hr hA))

omit [BorelSpace E] [FiniteDimensional ℝ E] [Nontrivial E] [μ.IsAddHaarMeasure] in
theorem base_band (hε : 0 < ε) (hr : 0 < R) (hA : 0 < A)
    (hv : ∀ᵐ x ∂μ, v x ∈ Icc (0:ℝ) A) :
    Band μ z R A A ε v := by
  have h₁ : ∀ᵐ x ∂μ, v x ∈ Icc (A-A) A := by simpa using hv
  refine ⟨h₁.mono fun _ hx _ => hx,?_⟩
  intro e j hs
  have he : burden μ z R (gap e j v) = 0 := by
    apply integral_eq_zero_of_ae
    filter_upwards [h₁] with x hx
    change exterior z R x * max (-(j*(v x-e))) 0 = 0
    rw [max_eq_right (neg_nonpos.mpr (hs.gap hx).1),mul_zero]
  rw [he]
  positivity

end NonLocalLib.Application.E5Parabolic
