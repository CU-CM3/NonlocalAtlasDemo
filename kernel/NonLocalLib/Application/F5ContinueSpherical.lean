module

public import NonLocalLib.Application.F5ContinueBent
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Calibration by nested spheres

The comparison sign is positive on points closer to p and negative
elsewhere. Ties have negative sign, so a pair and its reversal sum
to at most zero, even before passing to almost-everywhere statements.
-/

@[expose] public section
noncomputable section

namespace NonLocalLib.Application.F5.Curvature
open MeasureTheory Set Filter Topology Metric
open scoped RealInnerProductSpace ENNReal Pointwise Classical

variable {n : ℕ} {s r t δ : ℝ} {E A : Set (Space n)} {e x p : Space n}
local notation "X" => Space n
local notation "vol" => (volume : Measure (Space n))

def order (p x y : X) : ℝ := if ‖y-p‖ < ‖x-p‖ then 1 else -1

theorem order_meas (p x : X) : Measurable (order p x) :=
  Measurable.ite (measurableSet_lt (by fun_prop) measurable_const) measurable_const measurable_const

theorem order_abs (p x y : X) : |order p x y| = 1 := by unfold order; split <;> simp

theorem order_reverse (p x y : X) : order p x y ≤ -order p y x := by
  unfold order
  split_ifs <;> linarith

theorem order_inward {z : X} (h : 2*⟪x-p,z⟫ < -(‖z‖^2)) : order p x (x+z) = 1 := by
  unfold order
  apply ite_eq_left
  rw [show x+z-p = (x-p)+z by abel]
  by_contra! hq
  have hs := pow_le_pow_left₀ (norm_nonneg _) hq 2
  rw [norm_add_sq_real] at hs
  linarith

def normal (p x : X) := ‖x-p‖⁻¹ • (x-p)

theorem normal_unit (h : 1/2 ≤ ‖x-p‖) : ‖normal p x‖ = 1 := by
  have hp : 0 < ‖x-p‖ := by linarith
  rw [normal,norm_smul,Real.norm_of_nonneg (by positivity),inv_mul_cancel₀ hp.ne']

theorem one_inward (h : 1/2 ≤ ‖x-p‖) {z : X} (hz : z ∉ bent (normal p x)) :
    order p x (x+z) = 1 ∨ order p x (x+ -z) = 1 := by
  have hp : 0 < ‖x-p‖ := by linarith
  change ¬ |⟪normal p x,z⟫| ≤ ‖z‖^2 at hz
  rw [normal,real_inner_smul_left,abs_mul,abs_of_pos (by positivity),inv_mul_le_iff₀ hp] at hz
  have hh := mul_le_mul_of_nonneg_right h (sq_nonneg ‖z‖)
  rcases le_total 0 ⟪x-p,z⟫ with ht|ht
  · rw [abs_of_nonneg ht] at hz
    right
    apply order_inward
    rw [inner_neg_right,norm_neg]
    linarith
  rw [abs_of_nonpos ht] at hz
  exact .inl (order_inward (by linarith))

theorem pair_bound (h : 1/2 ≤ ‖x-p‖) (hr : r ≤ δ) (s : ℝ) (z : X) :
    -(2 * loss s r δ (normal p x) z) ≤
      order p x (x+z) * shell s r δ z + order p x (x+ -z) * shell s r δ (-z) := by
  have h₀ : 0 ≤ shell s r δ z := sub_nonneg.mpr (cut_mono s hr z)
  have h₁ : -1 ≤ order p x (x+z) := (abs_le.mp (order_abs _ _ _).le).1
  have h₂ : -1 ≤ order p x (x+ -z) := (abs_le.mp (order_abs _ _ _).le).1
  rw [show shell s r δ (-z) = shell s r δ z by simp [shell,cut],← add_mul]
  by_cases hz : z ∈ bent (normal p x)
  · rw [loss,indicator_of_mem hz,← neg_mul]
    exact mul_le_mul_of_nonneg_right (by linarith) h₀
  rw [loss,indicator_of_notMem hz,mul_zero,neg_zero]
  apply mul_nonneg _ h₀
  rcases one_inward h hz with h'|h' <;> linarith

variable [NeZero n]

theorem int_weight {w : X → ℝ} (hw : Measurable w) (hb : ∀ y, |w y| = 1)
    (hs : 0 < s) (hr : 0 < r) (x : X) :
    Integrable (fun y => w y * cut s r (y-x)) vol := by
  refine ((int_cut (n:=n) hs hr).comp_sub_right x).mono'
    (hw.mul ((cut_meas n s r).comp (measurable_id.sub_const x))).aestronglyMeasurable ?_
  exact Eventually.of_forall fun y => by
    rw [Real.norm_eq_abs,abs_mul,hb,one_mul,abs_of_nonneg (cut_nonneg _ _ _)]

theorem int_order (hs : 0 < s) (hr : 0 < r) (hd : 0 < δ) (p x : X) :
    Integrable (fun y => order p x y * shell s r δ (y-x)) vol := by
  simp_rw [shell,mul_sub]
  exact (int_weight (order_meas p x) (order_abs p x) hs hr x).sub
    (int_weight (order_meas p x) (order_abs p x) hs hd x)

theorem radial_lower (hs : 0 < s) (hs' : s < 1) (hr : 0 < r) (hr' : r ≤ δ)
    (hd : 0 < δ) (hd' : δ ≤ 1/8) (hx : 1/2 ≤ ‖x-p‖) :
    -(error n s * δ^(1-s)) ≤ ∫ y, order p x y * shell s r δ (y-x) := by
  let g := fun z : X => order p x (x+z) * shell s r δ z
  have hi : Integrable g vol := by
    simpa [g] using (int_order hs hr hd p x).comp_add_left x
  have hi' : Integrable (fun z => g (-z)) vol := hi.comp_neg
  have hl := int_loss hs hr hd (normal p x)
  have hh := integral_mono (hl.const_mul (2:ℝ)).neg (hi.add hi') (pair_bound hx hr' s)
  change (∫ z, -(2 * loss s r δ (normal p x) z)) ≤ (∫ z, g z + g (-z)) at hh
  rw [integral_neg,integral_const_mul,integral_add hi hi',integral_neg_eq_self] at hh
  have hbound := sum_loss hs hs' (normal_unit hx) hr hd hd'
  rw [← integral_add_left_eq_self (fun y => order p x y * shell s r δ (y-x)) x]
  simp only [add_sub_cancel_left]
  change _ ≤ ∫ z, g z
  linarith only [hh,hbound]

theorem compare_weight (hs : 0 < s) (hs' : s < 1) (hr : 0 < r) (hr' : r ≤ δ)
    (hd : 0 < δ) (hd' : δ ≤ 1/8) (hx : 1/2 ≤ ‖x-p‖)
    (he : MeasurableSet E) {w : X → ℝ} (hw : Measurable w) (hb : ∀ y, |w y| = 1)
    (hne : ∀ y, order p x y ≤ w y) (hfar : ∀ y, phase E y ≤ w y) :
    truncated s δ E x - error n s * δ^(1-s) ≤ ∫ y, w y * cut s r (y-x) := by
  rw [sub_eq_add_neg]
  refine (add_le_add le_rfl (radial_lower hs hs' hr hr' hd hd' hx)).trans ?_
  rw [truncated,← integral_add (int_signed hs hd he x) (int_order hs hr hd p x)]
  apply integral_mono ((int_signed hs hd he x).add (int_order hs hr hd p x))
    (int_weight hw hb hs hr x)
  intro y
  have h₀ : 0 ≤ shell s r δ (y-x) := sub_nonneg.mpr (cut_mono s hr' _)
  refine (add_le_add (mul_le_mul_of_nonneg_right (hfar y) (cut_nonneg s δ (y-x)))
    (mul_le_mul_of_nonneg_right (hne y) h₀)).trans_eq ?_
  unfold shell
  ring

theorem tangent_lower (hs : 0 < s) (hs' : s < 1) (hr : 0 < r) (hr' : r ≤ δ)
    (hd : 0 < δ) (hd' : δ ≤ 1/8) (he : MeasurableSet E) (hu : ‖e‖ = 1)
    (ht : ball (-e) 1 ⊆ E) :
    truncated s δ E 0 - error n s * δ^(1-s) ≤ truncated s r E 0 := by
  refine compare_weight hs hs' hr hr' hd hd' (p:=-e) (by simp [hu]; norm_num)
    he (phase_meas he) (phase_abs E) ?_ (fun y => le_rfl)
  intro y
  by_cases h : ‖y- -e‖ < ‖(0:X) - -e‖
  · have hy : y ∈ E := ht (by rw [mem_ball,dist_eq_norm]; simpa [hu] using h)
    rw [order,phase,ite_eq_left h,ite_eq_left hy]
  rw [order,ite_eq_right h]
  exact (abs_le.mp (phase_abs E y).le).1

#print axioms tangent_lower

end NonLocalLib.Application.F5.Curvature
