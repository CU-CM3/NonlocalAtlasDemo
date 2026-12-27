module

public import NonLocalLib.Application.I6GradedRealize
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Convergence for a moving breakpoint away from its null exceptional set
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.I6.Graded
open MeasureTheory Filter Topology Set Metric
open Real
open scoped ENNReal NNReal RealInnerProductSpace Classical ContDiff

open H7Continue Reference
variable {d N M k : ℕ} {h C A ρ s Y γ a b r t : ℝ}
    {ι σ : Type*} [Fintype ι] [DecidableEq ι]
    {H F E Z : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [NormedAddCommGroup Z]
    {B : Base H F} {U : Submodule ℝ F} {W : Submodule ℝ H}
    {y : ℝ} {u v : F}
open NonLocalLib.Kernel.Extension
namespace Cylinder

variable {L : ℕ → ℝ} {w : ℕ → F} {n i j : ℕ}


variable {R : ℕ → ℝ}

theorem ramp_tendsto (B : Base H F) (v : F) (s : ℝ)
    (h : Tendsto R atTop (𝓝 r)) (hy : y ≠ r) :
    Tendsto (fun n => ramp B s (R n) v y) atTop (𝓝 (ramp B s r v y)) := by
  rcases hy.lt_or_gt with hl|hl
  · have hp : Tendsto (fun n => piece B (R n) v y) atTop (𝓝 (piece B r v y)) :=
      ((piece_cont B v).tendsto (r,y)).comp (h.prodMk_nhds tendsto_const_nhds)
    rw [ramp,ite_eq_left hl.le]
    refine (tendsto_const_nhds.smul hp).congr' ?_
    filter_upwards [h.eventually_const_lt hl] with n hn
    exact (ite_eq_left hn.le).symm
  rw [ramp,ite_eq_right hl.not_ge]
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [h.eventually_lt_const hl] with n hn
  exact (ite_eq_right hn.not_ge).symm

def variation (B : Base H F) (s a b : ℝ) (v : F) (y : ℝ) :=
  ‖ramp B s a v y - ramp B s b v y‖^2

theorem variation_bound (B : Base H F) (v : F) (ha : a ≤ Y) (hb : b ≤ Y) (hy : 0 ≤ y) :
    ‖variation B s a b v y‖ ≤ factor s y ^ 2 * (4 * (Y^2 * ‖v‖^2 + ‖B.inc v‖^2)) := by
  unfold variation
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  apply (pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le _ _) 2).trans
  nlinarith only [ramp_bound (s:=s) B v ha hy,ramp_bound (s:=s) B v hb hy,
    sq_nonneg (‖ramp B s a v y‖-‖ramp B s b v y‖)]

theorem variation_integral (B : Base H F) (S : Scale s Y) (v : F) (a b : ℝ) :
    ‖atom B S a v - atom B S b v‖^2 = ∫ y, variation B s a b v y ∂measure Y := by
  rw [square]
  apply integral_congr_ae
  filter_upwards [Lp.coeFn_sub (atom B S a v) (atom B S b v),atom_rep B S a v,
    atom_rep B S b v] with y he ha hb
  simp only [he,Pi.sub_apply,ha,hb,variation]

end Cylinder

end NonLocalLib.Application.I6.Graded
