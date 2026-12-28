module

public import NonLocalLib.Application.E8FifthStationary
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# E8 · Uniform absolute error of the rescaled flow

Bonforte, Sire and Vázquez, journal version (2015), pp. 4–19.
Use the endpoint inequality with t/step and t. The stationary
identity bounds the power error by two times a single potential
error. The final estimate remains valid arbitrarily close to a
Dirichlet boundary where the profile may approach zero.
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.E8Fifth
open MeasureTheory Filter Topology Set Metric Module Real
open scoped NNReal ENNReal RealInnerProductSpace

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsFiniteMeasure μ]
    {G : X → X → ℝ} {u : ℝ → X → ℝ} {f g S T : X → ℝ}
    {m a b c h t τ K M B A δ ε p q r x y z : ℝ}

theorem Equation.uniform (h : Equation μ G m u) (hm : 1 < m) (hk : Green μ G K)
    (ho : ScaleOrder m u) :
    TendstoUniformly (v m u) (profile m u) atTop := by
  have hb : BoundedOrbit m (limitHeight m K) u := ⟨ho,fun _ => h.bounded hm hk ho⟩
  have hi := hb.green (limitHeight_pos hm hk.pos) hk
  have hp := sub_pos.mpr hm
  have hm₀ := zero_lt_one.trans hm
  have hstep := zero_lt_one.trans (step_gt hm)
  apply Metric.tendstoUniformly_iff.mpr
  intro ε hε
  have hu := Metric.tendstoUniformly_iff.mp hi ((m-1)*ε^m/2) (by positivity)
  have hd : Tendsto (fun t : ℝ => (step m)⁻¹*t) atTop atTop :=
    tendsto_id.const_mul_atTop (inv_pos.mpr hstep)
  filter_upwards [eventually_gt_atTop (0:ℝ),hd.eventually hu] with t ht hε'
  intro x
  let τ := (step m)⁻¹*t
  have hτ : 0 < τ := by unfold τ; positivity
  have hb' := (h.between hm ho hτ x).2
  rw [show step m * τ = t from mul_inv_cancel_left₀ hstep.ne' t] at hb'
  have hj := hk.up (hb.bound t ht) hb.limit_box (hb.up ht) x
  have h₁ : potential μ G (profile m u) x - potential μ G (v m u τ) x <
      (m-1)*ε^m/2 :=
    (le_abs_self _).trans_lt (by rw [← Real.dist_eq]; exact hε' x)
  have hx := sub_nonneg.mpr (hb.up ht x)
  have herr := Real.add_rpow_le_rpow_add hx (h.scaled_pos ht x) hm.le
  rw [sub_add_cancel] at herr
  rw [Real.dist_eq,abs_of_nonneg hx]
  apply (Real.rpow_lt_rpow_iff hx hε.le hm₀).mp
  apply lt_of_mul_lt_mul_left _ hp.le
  linarith only [h₁,hj,hb',h.steady hm hk ho x,mul_le_mul_of_nonneg_left herr hp.le]

theorem Equation.absolute_error (h : Equation μ G m u) (hm : 1 < m)
    (hk : Green μ G K) (ho : ScaleOrder m u) (hε : 0 < ε) :
    ∀ᶠ t in atTop, ∀ x, t^(exponent m) * |u t x - separated m (profile m u) t x| < ε := by
  filter_upwards [eventually_gt_atTop (0:ℝ),
    Metric.tendstoUniformly_iff.mp (h.uniform hm hk ho) ε hε] with t ht hh
  intro x
  have hp := Real.rpow_pos_of_pos ht (exponent m)
  rw [← abs_of_pos hp,← abs_mul,mul_sub,separated,mul_div_cancel₀ _ hp.ne',
    ← Real.dist_eq,dist_comm]
  exact hh x

#print axioms Equation.uniform
#print axioms Equation.absolute_error

end NonLocalLib.Application.E8Fifth
