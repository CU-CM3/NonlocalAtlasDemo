module

public import NonLocalLib.Application.I6HeightLower
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# I6 · Height constants for a single spectral mode

At half order compare the target algebraic scale with the lower bound. This concerns the multiplier of a logarithm, independently of the grading and the base approximation.
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.I6.Graded.Fifth

open MeasureTheory Set Filter Topology
open scoped RealInnerProductSpace ENNReal
open NonLocalLib.Kernel.Extension NonLocalLib.Kernel.Energy
open Cylinder Mesh Real


variable {s m k Y : ℝ}
    {H F E : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {B : Base H F}
    [CompleteSpace H] [CompleteSpace E]
    {V : Submodule ℝ E} [V.HasOrthogonalProjection]

theorem rate_comparison {a p : ℝ} (h : 2*k*a < p) (C : ℝ) :
    ∀ᶠ N : ℝ in atTop, C*(a*Real.log N*N^(-p)) < exp (-(2*k*(a*Real.log N))) := by
  have ht := ((tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 1 _ (sub_pos.mpr h)).comp
    Real.tendsto_log_atTop).const_mul (C*a)
  rw [mul_zero] at ht
  filter_upwards [ht.eventually (gt_mem_nhds zero_lt_one),eventually_gt_atTop (0:ℝ)] with N hu hN
  rw [Real.rpow_def_of_pos hN]
  have he : (C*a)*(Real.log N * exp (-(p-2*k*a)*Real.log N)) < 1 := by
    simpa only [Function.comp_apply,Real.rpow_one] using hu
  have hv := mul_lt_mul_of_pos_right he (exp_pos (-(2*k*(a*Real.log N))))
  rw [one_mul,mul_assoc,mul_assoc,mul_assoc,← Real.exp_add,
    show -(p-2*k*a)*Real.log N + -(2*k*(a*Real.log N)) = Real.log N*(-p) by ring] at hv
  exact lt_of_eq_of_lt (by ring) hv

theorem low_height {a : ℝ} (n : ℕ) (C : ℝ)
    (hk : 0 < k) (h : 2*k*a < (1+1/2)/((n:ℝ)+1))
    {i : ℕ} (he : k^2 = B.e i) {u : H}
    (hu : fractional B.basis B.e (1/2) (B.basis i) u) :
    ∀ᶠ N : ℝ in atTop, ∀ (D : Slab B E (1/2) (a*Real.log N)) (V : Submodule ℝ E)
      [V.HasOrthogonalProjection],
      C*countRate (a*Real.log N) (2*(1/2)) (1+1/2) N n <
        ‖u-discrete D.J V (B.basis i)‖ := by
  filter_upwards [rate_comparison h (k*C)] with N hn
  intro D V _
  apply lt_of_mul_lt_mul_left _ hk.le
  rw [← mul_assoc,countRate,show 2*(1/2:ℝ)=1 by norm_num,Real.rpow_one]
  exact hn.trans_le (mode_tail D V hk he hu)

#print axioms low_height

end NonLocalLib.Application.I6.Graded.Fifth
