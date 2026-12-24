module

public import NonLocalLib.Application.S05
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# S05 · a first-order consistency model in the transition layer

Keep the same tail quadrature in both rows and replace the local
gradient and curvature by centered differences. Even when the
first moment of the tail grows like 1/h, its coefficient multiplies
a second-order error.
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.S05.Differences
open MeasureTheory Set NonLocalLib.Kernel.Directional

def slope (u : ℝ → ℝ) (x h : ℝ) := (u (x+h)-u (x-h))/(2*h)

theorem slope_error {u : ℝ → ℝ} {M h : ℝ} (hh : 0 < h) (hu : ContDiff ℝ 3 u)
    (d : ∀ x, ‖iteratedFDeriv ℝ 3 u x‖ ≤ M) (x : ℝ) :
    |slope u x h - fderiv ℝ u x 1| ≤ M/2 * h^2 := by
  have p := remainder hu d x (h • (1:ℝ))
  have m := remainder hu d x ((-h) • (1:ℝ))
  rw [quad_smul,map_smul,smul_eq_mul,smul_eq_mul,mul_one,
    Real.norm_eq_abs,abs_of_pos hh] at p
  rw [quad_smul,map_smul,smul_eq_mul,smul_eq_mul,mul_one,← sub_eq_add_neg,
    Real.norm_eq_abs,abs_neg,abs_of_pos hh,neg_sq] at m
  unfold slope
  rw [abs_le]
  have hp := abs_le.mp p
  have hm := abs_le.mp m
  constructor
  · rw [le_sub_iff_add_le,le_div_iff₀ (by positivity)]
    linarith only [hp.1,hm.2]
  · rw [sub_le_iff_le_add,div_le_iff₀ (by positivity)]
    linarith only [hp.2,hm.1]

-- claim: S05-result-3@1
/-- Model for first-order differencing at a transition node
x ≥ h. The derivative replacement error is at most 3Mh/2
uniformly in the horizon. The nonlocal tail rule is unchanged,
so this checks neither its separate quadrature error nor the
reported full-solution convergence experiment. -/
theorem layer_row (ν : Measure ℝ) {x δ M h : ℝ} (hh : 0 < h) (hx : h ≤ x)
    (tail : ∀ᵐ s ∂ν, s ∈ Icc x δ)
    (hi : Integrable (fun s => s^2) ν) (hm : (∫ s, s^2 ∂ν) ≤ 1/2)
    (u : ℝ → ℝ) (hu : ContDiff ℝ 3 u) (hM : 0 ≤ M)
    (d : ∀ t, ‖iteratedFDeriv ℝ 3 u t‖ ≤ M) :
    |mixed ν u x (slope u x h) (-difference u x h 1) -
      mixed ν u x (fderiv ℝ u x 1) (quad u x 1)| ≤ 3*M*h/2 := by
  have hx' := hh.trans_le hx
  have first : Integrable (fun s => s) ν := by
    apply (hi.div_const x).mono' continuous_id.aestronglyMeasurable
    filter_upwards [tail] with s hs
    rw [id,Real.norm_eq_abs,abs_of_pos (hx'.trans_le hs.1),le_div_iff₀ hx',sq]
    exact mul_le_mul_of_nonneg_left hs.1 (hx'.le.trans hs.1)
  let m := ∫ s, s ∂ν
  let A := 1 - 2*(∫ s, s^2 ∂ν) + 2*x*m
  have h₀ : 0 ≤ m := integral_nonneg_of_ae (tail.mono fun _ ht => hx'.le.trans ht.1)
  have h₁ : x*m ≤ ∫ s, s^2 ∂ν := by
    unfold m
    rw [←integral_const_mul]
    apply integral_mono_ae (first.const_mul x) hi
    filter_upwards [tail] with s hs
    rw [sq]
    exact mul_le_mul_of_nonneg_right hs.1 (hx'.le.trans hs.1)
  have h₂ : h*m ≤ 1/2 := (mul_le_mul_of_nonneg_right hx h₀).trans (h₁.trans hm)
  have ha : A ∈ Icc (0:ℝ) 1 := by
    unfold A
    exact ⟨by linarith only [mul_nonneg hx'.le h₀,hm],by linarith only [h₁]⟩
  have center : |difference u x h 1 + quad u x 1| ≤ M*h := by
    simpa using centered hu d hh x 1
  have sa := mul_le_mul_of_nonneg_left (slope_error hh hu d x) (show 0 ≤ 2*m by positivity)
  have B : 2*m * |slope u x h - fderiv ℝ u x 1| ≤ M*h/2 := by
    linarith only [sa,mul_le_mul_of_nonneg_left h₂ (show 0 ≤ M*h by positivity)]
  have D := mul_le_of_le_one_left (abs_nonneg (difference u x h 1 + quad u x 1)) ha.2
  unfold mixed
  change |(_ + A*_ + 2*m*_) - (_ + A*_ + 2*m*_)| ≤ _
  rw [abs_le]
  have k₁ := abs_le.mp (show |A*(difference u x h 1 + quad u x 1)| ≤ M*h by
    rw [abs_mul,abs_of_nonneg ha.1]; exact D.trans center)
  have k₂ := abs_le.mp (show |2*m*(slope u x h-fderiv ℝ u x 1)| ≤ M*h/2 by
    rw [abs_mul,abs_of_nonneg (show 0 ≤ 2*m by positivity)]; exact B)
  constructor <;> linarith only [k₁.1,k₁.2,k₂.1,k₂.2]

#print axioms layer_row
end NonLocalLib.Application.S05.Differences
