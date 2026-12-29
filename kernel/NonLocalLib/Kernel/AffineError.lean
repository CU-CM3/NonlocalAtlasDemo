module
public import NonLocalLib.Kernel.FlowTest
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# A first-order approximation allowing an unbounded auxiliary displacement
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Kernel.Slicing
open MeasureTheory Filter Topology Set Metric
open scoped ENNReal NNReal RealInnerProductSpace
open Module
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {D A J : Set E} {e n x : E} {r : ℝ}

variable {s t K M R L : ℝ} {f g : E → ℝ} {y z p : E}

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem along_ball (h : ‖p‖ ≤ 2*r) (ht : t ∈ Icc (0:ℝ) 1) :
    x + t • p ∈ closedBall x (2*r) := by
  rw [mem_closedBall,dist_eq_norm,add_sub_cancel_left,norm_smul,Real.norm_eq_abs,abs_of_nonneg ht.1]
  exact (mul_le_of_le_one_left (norm_nonneg _) ht.2).trans h

def flatApprox (f : E → ℝ) (x : E) (R K : ℝ) : Prop :=
  ∃ A : E →L[ℝ] ℝ, ∀ y ∈ closedBall x (2*R), |f y - f x - A (y-x)| ≤ K * dist y x

theorem flat_of_flow (hi : Integrable f volume) (hr : 0 < r) (hs : 3*r ≤ s)
    (hR : r ≤ R) (hl : 0 ≤ L)
    (h : ∀ p : E, ∃ g : E → ℝ, Integrable g volume ∧
        flow g x p s (L * ‖p‖ * ‖p‖ / R) ∧
        ∀ y ∈ closedBall x (2*r),
          |fderiv ℝ (smoothScreen f hr) y p - smoothScreen g hr y| ≤ K * ‖p‖) :
    flatApprox (smoothScreen f hr) x r (2*K + 2*rate E L) := by
  have hR' := hr.trans_le hR
  refine ⟨fderiv ℝ (smoothScreen f hr) x,fun y hy => ?_⟩
  let p := y-x
  have hp : ‖p‖ ≤ 2*r := by simpa [p,dist_eq_norm] using mem_closedBall.mp hy
  obtain ⟨g,hg,hg',ha⟩ := h p
  have hf : Differentiable ℝ (smoothScreen f hr) := fun z => (smooth_has_deriv hi hr z).1
  have hb : Differentiable ℝ (smoothScreen g hr) := fun z => (smooth_has_deriv hg hr z).1
  have he : y = x + p := (add_sub_cancel _ _).symm
  change |smoothScreen f hr y - _ - fderiv ℝ (smoothScreen f hr) x p| ≤ _
  rw [dist_eq_norm]
  conv_lhs => arg 1; lhs; lhs; rw [he]
  apply segment_error hf
  intro t ht
  have hw := ha _ (along_ball hp ht)
  have hu := ha x (mem_closedBall_self (by positivity))
  have hrate : rate E (L * ‖p‖ * ‖p‖ / R) ≤ 2*rate E L * ‖p‖ := by
    rw [show rate E (L * ‖p‖ * ‖p‖ / R) = rate E L * ‖p‖ * (‖p‖ / R)
      by unfold rate; ring]
    have hx : ‖p‖ / R ≤ 2 := (div_le_iff₀ hR').mpr (by linarith)
    nlinarith [mul_le_mul_of_nonneg_left hx (mul_nonneg (rate_nonneg E hl) (norm_nonneg p))]
  have hc : |smoothScreen g hr (x + t • p) - smoothScreen g hr x| ≤ 2*rate E L * ‖p‖ := by
    apply segment_control hb
    intro u hu
    rw [smul_smul,map_smul,smul_eq_mul,abs_mul,abs_of_nonneg ht.1]
    have hu' : u*t ∈ Icc (0:ℝ) 1 :=
      ⟨mul_nonneg hu.1 ht.1,(mul_le_of_le_one_left ht.1 hu.2).trans ht.2⟩
    exact (mul_le_of_le_one_left (abs_nonneg _) ht.2).trans
      ((flow_deriv hg' hg hr hs (along_ball hp hu')).trans hrate)
  rw [abs_le] at hw hu hc ⊢
  change -( (2*K+2*rate E L) * ‖p‖) ≤ _ ∧ _ ≤ (2*K+2*rate E L) * ‖p‖
  constructor <;> linarith

#print axioms along_ball
#print axioms flat_of_flow

end NonLocalLib.Kernel.Slicing
