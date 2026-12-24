module

public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Group.Integral
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic.Ring

/-!
# H6 · Drift, memory and the inverse clock

Chen, author manuscript of 5 March 2017, PDF pp. 3, 6–9.
Use zero extensions in time to express the causal convolution
as an integral over the real line.
-/

public section
namespace NonLocalLib.Application.H6Clock
open MeasureTheory Real Filter Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

-- claim: H6-t2-3@1
/-- Along a convergent sequence of times, the expectations in (i)
converge in the Banach space if the clock converges a.s. and the
orbit is bounded and continuous. Apply this to both f and Lf.
The generator interchange, clock properties and the difference
quotient in (ii) are outside the conclusion. -/
theorem clock_mean {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (T : ℝ → E) {M : ℝ} (U : ℕ → Ω → ℝ) (u : Ω → ℝ)
    (hc : Continuous T) (hb : ∀ t, ‖T t‖ ≤ M)
    (hm : ∀ i, AEStronglyMeasurable (fun ω => T (U i ω)) μ)
    (ht : ∀ᵐ ω ∂μ, Tendsto (fun i => U i ω) atTop (𝓝 (u ω))) :
    Tendsto (fun i => ∫ ω, T (U i ω) ∂μ) atTop (𝓝 (∫ ω, T (u ω) ∂μ)) ∧
    ‖∫ ω, T (u ω) ∂μ‖ ≤ M := by
  constructor
  · refine tendsto_integral_of_dominated_convergence (fun _ => M)
      hm (integrable_const M) (fun i => Eventually.of_forall fun ω => hb _) ?_
    filter_upwards [ht] with ω hω
    exact (hc.tendsto _).comp hω
  · simpa using (norm_integral_le_of_norm_le_const
      (μ := μ) (f := fun ω => T (u ω)) (Eventually.of_forall fun ω => hb (u ω)))

#print axioms clock_mean

variable [CompleteSpace E]

/-- A real Laplace parameter for a Banach-space-valued function. -/
noncomputable def transform (s₀ : ℝ) (v : ℝ → E) : E :=
  ∫ t, exp (-s₀*t) • v t

/-- Fubini and a time translation factor the memory convolution. -/
theorem memory (s₀ : ℝ) (w : ℝ → ℝ) (v : ℝ → E)
    (hi : Integrable (Function.uncurry (fun t s : ℝ =>
      exp (-s₀*t) • (w (t-s) • v s))) (volume.prod volume)) :
    transform s₀ (fun t => ∫ s, w (t-s) • v s) = transform s₀ w • transform s₀ v := by
  unfold transform
  simp_rw [← integral_smul]
  rw [integral_integral_swap hi]
  apply integral_congr_ae
  refine Eventually.of_forall fun s => ?_
  have he (t : ℝ) : exp (-s₀*t) • (w (t-s) • v s) =
      (exp (-s₀*(t-s)) * w (t-s)) • (exp (-s₀*s) • v s) := by
    rw [smul_smul, smul_smul, mul_right_comm, ← exp_add,
      show -s₀*(t-s) + -s₀*s = -s₀*t by ring]
  simp_rw [he]
  rw [integral_smul_const, integral_sub_right_eq_self (fun z => exp (-s₀*z) * w z) s]
  rfl

-- claim: H6-t1-1@1
/-- Uniqueness step, retaining the drift κ from (1.5). Write v
for the causal difference of two solutions. The transformed weak
identity, product integrability, tail transform and injectivity of
the resolvent equation are assumed. The conclusion is zero Laplace
transform at the chosen λ, before Laplace inversion and identification
with the stochastic representation. -/
theorem unique_transform {s₀ κ φ : ℝ} (w : ℝ → ℝ) (v : ℝ → E) (L : E → E)
    (hi : Integrable (Function.uncurry (fun t s : ℝ =>
      exp (-s₀*t) • (w (t-s) • v s))) (volume.prod volume))
    (tail : s₀ * transform s₀ w = φ)
    (he : L (transform s₀ v) = s₀ • (κ • transform s₀ v +
      transform s₀ (fun t => ∫ s, w (t-s) • v s)))
    (hr : ∀ x, L x = (κ*s₀ + φ) • x → x = 0) :
    transform s₀ v = 0 := by
  apply hr
  rw [he, memory s₀ w v hi, smul_add, smul_smul, smul_smul, ← add_smul, tail, mul_comm s₀ κ]

#print axioms unique_transform

end NonLocalLib.Application.H6Clock
