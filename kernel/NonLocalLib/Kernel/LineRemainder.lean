module
public import NonLocalLib.Kernel.LineParts
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Removing the absolutely continuous and atomic parts of a weak derivative
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Kernel.Slicing
open MeasureTheory Filter Topology Set Metric
open scoped ENNReal NNReal RealInnerProductSpace
open NonLocalLib.Kernel.SliceLimit
variable {μ ν : Measure ℝ} {w f g : ℝ → ℝ} {a b t : ℝ}

def remainder (w f : ℝ → ℝ) (μ : Measure ℝ) (g : ℝ → ℝ) (t : ℝ) :=
  w t - cumulative volume f t - cumulative μ g t

def testsAs (w f : ℝ → ℝ) (μ : Measure ℝ) (g : ℝ → ℝ) (q : Test (Icc a b)) : Prop :=
  -(∫ t, w t * q.d t) = (∫ t, f t * q.φ t) + ∫ t, g t * q.φ t ∂μ

theorem integrable_times_test {X : Type*} [TopologicalSpace X] [MeasurableSpace X]
    [OpensMeasurableSpace X] {ρ : Measure X} {u v : X → ℝ} (hu : Integrable u ρ)
    (hv : Continuous v) (hc : HasCompactSupport v) :
    Integrable (fun x => u x * v x) ρ := by
  obtain ⟨c,hb⟩ := hc.exists_bound_of_continuous hv
  exact hu.mul_bdd hv.aestronglyMeasurable (Eventually.of_forall hb)

theorem derivative_compact {D : Set ℝ} (q : Test D) : HasCompactSupport q.d :=
  (test_deriv q) ▸ q.compact.deriv

theorem test_inside (u : ℝ → ℝ) (q : Test (Icc a b)) :
    (∫ x, u x * q.d x) = ∫ x in Ioo a b, u x * q.d x := by
  rw [← integral_Icc_eq_integral_Ioo]
  refine (setIntegral_eq_integral_of_forall_compl_eq_zero ?_).symm
  intro x hx
  have hn : q.d x = 0 := by
    rw [← test_deriv q]
    exact not_not.mp fun h => hx (q.inside (support_deriv_subset h))
  rw [hn,mul_zero]

variable [SFinite μ]

theorem remainder_integrable (hw : Integrable w volume) (hf : Integrable f volume)
    (hg : Integrable g μ) (a b : ℝ) : IntegrableOn (remainder w f μ g) (Ioo a b) :=
  (hw.integrableOn.sub (cumulative_integrable hf a b)).sub (cumulative_integrable hg a b)

theorem remainder_zero (hw : Integrable w volume) (hf : Integrable f volume)
    (hg : Integrable g μ) (q : Test (Icc a b)) (ht : testsAs w f μ g q) :
    (∫ x in Ioo a b, remainder w f μ g x * q.d x) = 0 := by
  have h := q.continuous.integrable_of_hasCompactSupport (μ:=volume) (derivative_compact q)
  have hi := integrable_times_test hw q.continuous (derivative_compact q)
  rw [← test_inside]
  simp only [remainder,sub_mul]
  have hij : Integrable (fun x => w x * q.d x - cumulative volume f x * q.d x) volume :=
    hi.sub (half_pair hf h).1
  rw [integral_sub hij (half_pair hg h).1,
    integral_sub hi (half_pair hf h).1,parts hf q,parts hg q]
  unfold testsAs at ht
  linarith

#print axioms integrable_times_test
#print axioms derivative_compact
#print axioms test_inside
#print axioms remainder_integrable
#print axioms remainder_zero

end NonLocalLib.Kernel.Slicing
