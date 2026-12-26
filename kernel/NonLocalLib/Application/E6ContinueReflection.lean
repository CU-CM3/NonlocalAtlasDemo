module

public import NonLocalLib.Application.E6ContinueRestart
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# E6 · Recovering the endpoint identity from compact time tests

For a continuous function H with zero distributional derivative,
test against the primitive of the antisymmetric difference between
H and its reflection in the midpoint. A vanishing weight at the two
endpoints makes the test compactly supported and C¹. The pairing
is half the integral of the weighted square difference.
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.E6Continue
open MeasureTheory Filter Topology Real Set
open E6Mild E6MildTests E6StepMoment E5Tests
open NonLocalLib.Kernel ImplicitFlow ContractiveExtension
open scoped NNReal ENNReal RealInnerProductSpace


namespace Distribution
variable {a b : ℝ} {F g D : ℝ → ℝ}

def TimeTest (a b : ℝ) (η : ℝ → ℝ) : Prop :=
  ContDiff ℝ 1 η ∧ ∀ t, t ∉ Ioo a b → η t = 0

theorem reflected (F : ℝ → ℝ) (a b : ℝ) :
    (∫ t in a..b, F (a+b-t)) = ∫ t in a..b, F t := by
  rw [intervalIntegral.integral_comp_sub_left F,add_sub_cancel_right,add_sub_cancel_left]

theorem primitive_test (h : Continuous D) (hz : ∀ t, t ∉ Ioo a b → D t = 0)
    (he : (∫ t in a..b, D t) = 0) :
    ∃ η, TimeTest a b η ∧ deriv η = D := by
  let η := fun s => ∫ t in a..s, D t
  have hd (t : ℝ) : HasDerivAt η (D t) t :=
    intervalIntegral.integral_hasDerivAt_right (h.intervalIntegrable _ _)
      h.stronglyMeasurable.stronglyMeasurableAtFilter h.continuousAt
  have hd' : deriv η = D := funext fun t => (hd t).deriv
  have hc : ContDiff ℝ 1 η := contDiff_one_iff_deriv.mpr
    ⟨fun t => (hd t).differentiableAt,hd'.symm ▸ h⟩
  refine ⟨η,⟨hc,?_⟩,hd'⟩
  intro t ht
  unfold η
  rcases not_and_or.mp ht with h₀|h₀
  · have h' := le_of_not_gt h₀
    rw [intervalIntegral.integral_symm,intervalIntegral.integral_of_le h']
    apply neg_eq_zero.mpr
    apply integral_eq_zero_of_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
    exact hz r (fun h => (not_lt_of_ge hr.2) h.1)
  have h' := le_of_not_gt h₀
  rw [← intervalIntegral.integral_add_adjacent_intervals (h.intervalIntegrable a b)
    (h.intervalIntegrable b t),he,zero_add,intervalIntegral.integral_of_le h']
  apply integral_eq_zero_of_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
  exact hz r (fun h => (not_lt_of_ge hr.1.le) h.2)

theorem constant (hF : Continuous F) (hab : a < b)
    (h : ∀ η, TimeTest a b η → (∫ t in a..b, F t * deriv η t) = 0) : F a = F b := by
  let r := fun t => a+b-t
  let w := fun t => max 0 ((t-a)*(b-t))
  let D := fun t => w t*(F t-F (r t))
  have hr : Continuous r := continuous_const.sub continuous_id
  have hw : Continuous w := by unfold w; fun_prop
  have hD : Continuous D := hw.mul (hF.sub (hF.comp hr))
  have h₁ (t : ℝ) : w (r t) = w t := by
    unfold w r
    congr 1
    ring
  have h₂ (t : ℝ) : D (r t) = -D t := by
    unfold D
    rw [h₁,show r (r t) = t by unfold r; ring]
    ring
  have hz (t : ℝ) (ht : t ∉ Ioo a b) : D t = 0 := by
    have hp : (t-a)*(b-t) ≤ 0 := by
      rcases not_and_or.mp ht with h₀|h₀
      · exact mul_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)
      exact mul_nonpos_of_nonneg_of_nonpos (by linarith) (by linarith)
    unfold D w
    rw [max_eq_left hp,zero_mul]
  have he : (∫ t in a..b, D t) = 0 := by
    have hi : (∫ t in a..b, D (r t)) = ∫ t in a..b, D t := reflected D a b
    simp_rw [h₂,intervalIntegral.integral_neg] at hi
    linarith only [hi]
  obtain ⟨η,hη,hη'⟩ := primitive_test hD hz he
  have hi := h η hη
  rw [hη'] at hi
  have hj : (∫ t in a..b, F (r t)*D (r t)) = 0 :=
    (reflected (fun t => F t*D t) a b).trans hi
  have hk : (∫ t in a..b, F t*D t + F (r t)*D (r t)) = 0 := by
    have h₃ : Continuous (fun t => F t*D t) := hF.mul hD
    have h₄ : Continuous (fun t => F (r t)*D (r t)) := (hF.comp hr).mul (hD.comp hr)
    rw [intervalIntegral.integral_add (h₃.intervalIntegrable _ _)
      (h₄.intervalIntegrable _ _),hi,hj,zero_add]
  let A := fun t => w t*(F t-F (r t))^2
  have hA : Continuous A := hw.mul ((hF.sub (hF.comp hr)).pow 2)
  have heq : (fun t => F t*D t + F (r t)*D (r t)) = A := by
    funext t
    rw [h₂]
    unfold D A
    ring
  rw [heq] at hk
  have hx : EqOn F (F ∘ r) (Ioo a b) := by
    intro t ht
    by_contra hn
    have hpos : 0 < A t := mul_pos (lt_max_of_lt_right (mul_pos (sub_pos.mpr ht.1)
      (sub_pos.mpr ht.2))) (sq_pos_of_ne_zero (sub_ne_zero.mpr hn))
    have hlt := intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt
      hab (continuous_const (y := (0:ℝ))).continuousOn hA.continuousOn
      (fun _ _ => mul_nonneg (le_max_left _ _) (sq_nonneg _))
      ⟨t,⟨ht.1.le,ht.2.le⟩,hpos⟩
    rw [hk,intervalIntegral.integral_const,smul_zero] at hlt
    exact lt_irrefl _ hlt
  have h' := hx.closure hF (hF.comp hr)
  rw [closure_Ioo hab.ne] at h'
  simpa only [Function.comp_apply,r,add_sub_cancel_left] using h' (left_mem_Icc.mpr hab.le)

#print axioms constant

end Distribution

end NonLocalLib.Application.E6Continue
