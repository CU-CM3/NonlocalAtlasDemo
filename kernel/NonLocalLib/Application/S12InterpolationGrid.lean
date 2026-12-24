module

public import NonLocalLib.Application.S12InterpolationSupport
public import NonLocalLib.Application.S12InterpolationPointwise
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# S12 · The reconstruction norm (29) on an observed grid

For grid data extended by zero from Ω, the L² norm uses
the Euclidean length of the reconstructed vector. Bounded
observation sites and a common mesh cap give an explicit
constant. We prove integrability as part of the estimate.
-/

@[expose] public section
noncomputable section

namespace NonLocalLib.Application.S12.Interpolation

open Set Filter Topology Function NonLocalLib.Kernel.CubicSpline
open scoped Classical

variable {ι : Type*} [DecidableEq ι] [Fintype ι]
variable {h x y z s : ι → ℝ} {i j : ι} {u v w : ScalarMap ι}
variable {Hmax B M : ℝ}

open MeasureTheory

variable {ν : Measure (ι → ℝ)}

variable {Ω : Set (ι → ℝ)} {R H₀ : ℝ} {W : Displacement ι}

def squaredField (h : ι → ℝ) (Ω : Set (ι → ℝ)) (W : Displacement ι) (x : ι → ℝ) :=
  ∑ i, reconstruct h Ω (W i) x ^ 2

def gridNorm (h : ι → ℝ) (Ω : Set (ι → ℝ)) (W : Displacement ι) :=
  Real.sqrt (∫ x, squaredField h Ω W x)

def boxConstant (ι : Type*) [Fintype ι] (R H₀ : ℝ) :=
  Real.sqrt (volume.real (Metric.closedBall (0 : ι → ℝ) (R+2*H₀)) * dim ι)

theorem reconstruction_L2 (m : Mesh h Hmax) (le : Hmax ≤ H₀) (hp : 0 ≤ H₀)
    (bounded : ∀ x ∈ Ω, ‖x‖ ≤ R)
    (b : ∀ i, ∀ x ∈ Ω, |W i x| ≤ B) (hb : 0 ≤ B) :
    Integrable (squaredField h Ω W) ∧ gridNorm h Ω W ≤ boxConstant ι R H₀ * B := by
  let A := Metric.closedBall (0 : ι → ℝ) (R+2*H₀)
  let g := A.indicator (fun _ => dim ι * B^2)
  have am : MeasurableSet A := Metric.isClosed_closedBall.measurableSet
  have gi : Integrable g :=
    (integrableOn_const (measure_closedBall_lt_top.ne : volume A ≠ ⊤)).integrable_indicator am
  have pos (x : ι → ℝ) : 0 ≤ squaredField h Ω W x :=
    Finset.sum_nonneg (fun _ _ => sq_nonneg _)
  have e (x : ι → ℝ) : squaredField h Ω W x ≤ g x := by
    by_cases hx : x ∈ A
    · rw [show g x = dim ι * B^2 from indicator_of_mem hx _]
      have t (i : ι) : reconstruct h Ω (W i) x ^ 2 ≤ B^2 := by
        rw [← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) (reconstruct_bound m (b i) hb x) _
      exact (Finset.sum_le_sum (s := Finset.univ) (fun i _ => t i)).trans_eq (by simp [dim])
    have z (i : ι) : reconstruct h Ω (W i) x = 0 := reconstruct_zero m le hp bounded hx
    simp [squaredField,g,z,hx]
  have meas : Measurable (squaredField h Ω W) := by
    apply Finset.measurable_sum
    exact fun i _ => (RK_measurable h (Ω.indicator (W i))).pow_const 2
  have i : Integrable (squaredField h Ω W) := by
    apply gi.mono' meas.aestronglyMeasurable
    exact ae_of_all _ fun x => by rw [Real.norm_eq_abs,abs_of_nonneg (pos x)];exact e x
  refine ⟨i,(Real.sqrt_le_sqrt (integral_mono i gi e)).trans_eq ?_⟩
  unfold g
  rw [integral_indicator am,setIntegral_const,smul_eq_mul,← mul_assoc,
    Real.sqrt_mul (mul_nonneg measureReal_nonneg (dim_nonneg ι)),Real.sqrt_sq hb]
  rfl

#print axioms reconstruction_L2

end NonLocalLib.Application.S12.Interpolation
