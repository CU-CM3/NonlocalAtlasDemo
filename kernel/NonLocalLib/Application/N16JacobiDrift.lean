module

public import NonLocalLib.Application.N16JacobiSublinear
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# A bounded change of reciprocal radius costs vanishing error
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.N16.Jacobi
open MeasureTheory Filter Topology Set Metric
open Real
open scoped ENNReal NNReal Classical BigOperators

open scoped Real RealInnerProductSpace
open NonLocalLib.Kernel

variable {s t a b c d w p q x y z r R δ ε : ℝ} {i j k m n : ℕ}

theorem drift {F D G : ℝ → ℝ} (hd : ∀ x : ℝ, 0 < x → HasDerivAt F (D x) x)
    (ht : Tendsto D atTop (𝓝 0)) (hg : Tendsto G atTop atTop)
    (hc : ∀ᶠ x in atTop, |G x - x| ≤ c) :
    Tendsto (fun x => F (G x)-F x) atTop (𝓝 0) := by
  apply Metric.tendsto_nhds.mpr
  intro ε he
  let δ := ε / (|c|+1)
  have hp : 0 < δ := by unfold δ; positivity
  obtain ⟨a,ha⟩ := eventually_atTop.1 (ht.eventually (Metric.ball_mem_nhds _ hp))
  filter_upwards [eventually_gt_atTop (max a 0),hg.eventually (eventually_gt_atTop (max a 0)),hc]
    with x hx hy h
  have hf : ∀ z ∈ Ioi (max a 0), DifferentiableAt ℝ F z := fun z hz =>
    (hd z (lt_of_le_of_lt (le_max_right _ _) hz)).differentiableAt
  have hb : ∀ z ∈ Ioi (max a 0), ‖deriv F z‖ ≤ δ := by
    intro z hz
    obtain ⟨hz',hz''⟩ := max_lt_iff.mp (mem_Ioi.mp hz)
    rw [(hd z hz'').deriv,← dist_zero_right]
    exact (mem_ball.mp (ha z hz'.le)).le
  have hh := (convex_Ioi (max a 0)).norm_image_sub_le_of_norm_deriv_le hf hb hx hy
  rw [dist_zero_right]
  refine hh.trans_lt ?_
  rw [Real.norm_eq_abs]
  exact (mul_lt_mul_of_pos_left (h.trans_lt (by linarith [le_abs_self c])) hp).trans_eq
    (div_mul_cancel₀ ε (show |c|+1 ≠ 0 by positivity))

theorem power_drift (hl : s < 1) {G : ℝ → ℝ} (hg : Tendsto G atTop atTop)
    (hc : ∀ᶠ x in atTop, |G x - x| ≤ c) :
    Tendsto (fun x => G x^s-x^s) atTop (𝓝 0) := by
  exact drift (D:=fun x => s*x^(s-1))
    (fun _ hx => Real.hasDerivAt_rpow_const (Or.inl hx.ne'))
    (by simpa only [mul_zero] using (decay hl).const_mul s) hg hc

end NonLocalLib.Application.N16.Jacobi
