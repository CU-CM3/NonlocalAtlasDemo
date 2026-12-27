module

public import NonLocalLib.Application.E6LocalOrderSmooth
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Unit mass and conservation by smooth averaging
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.E6Continue.Spectral.LocalOrder
open MeasureTheory Filter Topology Set Metric
open Real
open scoped ENNReal NNReal Classical BigOperators

open E6Mild E6MildTests E6StepMoment E5Tests
open NonLocalLib.Kernel ImplicitFlow ContractiveExtension
open E6Conservation E12Energy Module FourierTransform
open scoped ContDiff RealInnerProductSpace
open E6TimePairing E6Dissipation E6Coercivity E6EulerSpatial
open Variation

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]
    {σ c r m a b h p q K B s d δ ε A D : ℝ} {φ ψ w v u g f : E → ℝ} {ξ z : E}
    {S M H : ℕ → ℝ} {V : ℕ → E → ℝ}

variable {η : E → ℝ} {β : ContDiffBump (0:E)}

theorem blend_total (hi : Integrable η) (hm : Measurable η) (hu : Measurable u)
    (ht : Integrable u) :
    Integrable (blend η u) ∧ (∫ x, blend η u x) = (∫ x, η x) * ∫ x, u x := by
  let F := fun z : E × E => η (z.1-z.2)*u z.2
  have hf : Measurable F :=
    (hm.comp (measurable_fst.sub measurable_snd)).mul (hu.comp measurable_snd)
  have hp : Integrable F (volume.prod volume) := by
    rw [integrable_prod_iff' hf.aestronglyMeasurable]
    refine ⟨Eventually.of_forall (fun y => (move_int hi y).mul_const (u y)),?_⟩
    simp only [F,norm_mul, integral_mul_const,integral_sub_right_eq_self (fun x => ‖η x‖)]
    exact ht.norm.const_mul _
  refine ⟨hp.integral_prod_left,?_⟩
  change (∫ x, ∫ y, F (x,y)) = _
  rw [← integral_prod _ hp,integral_prod_symm _ hp]
  simp only [F,integral_mul_const,integral_sub_right_eq_self,integral_const_mul]

def bump (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (n : ℕ) : ContDiffBump (0:E) :=
  ⟨(1/((n:ℝ)+1))/2,1/((n:ℝ)+1),by positivity,half_lt_self (by positivity)⟩

def kernelAt (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] (n : ℕ) := (bump E n).normed (volume : Measure E)

theorem smooth_k (n : ℕ) : ContDiff ℝ ∞ (kernelAt E n) := (bump E n).contDiff_normed

theorem compact_k (n : ℕ) : HasCompactSupport (kernelAt E n) := (bump E n).hasCompactSupport_normed

theorem int_k (n : ℕ) : Integrable (kernelAt E n) :=
  (smooth_k n).continuous.integrable_of_hasCompactSupport (compact_k n)

theorem total_k (hu : Measurable u) (ht : Integrable u) (n : ℕ) :
    Integrable (blend (kernelAt E n) u) ∧ (∫ x, blend (kernelAt E n) u x) = ∫ x, u x := by
  have ht' : (∫ x, kernelAt E n x) = 1 := (bump E n).integral_normed
  simpa only [ht',one_mul] using blend_total (int_k n) (smooth_k n).continuous.measurable hu ht

end NonLocalLib.Application.E6Continue.Spectral.LocalOrder
