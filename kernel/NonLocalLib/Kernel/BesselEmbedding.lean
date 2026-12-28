module

public import NonLocalLib.Kernel.SobolevTests
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FunProp

/-!
# Physical representatives for nonnegative Sobolev order

The inverse Bessel weight is at most one at every frequency. Its
inverse Fourier transform represents the same distribution as the
original coordinate, including all compactly supported test inputs.
-/

@[expose] public section
noncomputable section
open MeasureTheory FourierTransform TemperedDistribution Real Set Filter Topology
open scoped SchwartzMap ComplexConjugate ENNReal
namespace NonLocalLib.Kernel.FractionalObservation
open RadialDerivative
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {s : ℝ} {U W : Set E}

def liftWeight (s : ℝ) (ξ : E) : ℂ := (((1+‖ξ‖^2)^(-s/2):ℝ):ℂ)

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] in
theorem lift_bound (hs : 0 ≤ s) :
    L2Multiplier.Bound 1 (liftWeight (E:=E) s) where
  nonneg := zero_le_one
  measurable := by unfold liftWeight; fun_prop
  le ξ := by
    rw [liftWeight,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (by positivity)]
    exact Real.rpow_le_one_of_one_le_of_nonpos
      (le_add_of_nonneg_right (sq_nonneg _)) (by linarith)

def field (s : ℝ) : Data E →L[ℂ] Data E :=
  (fourierInvCLM ℂ (Data E)).comp (L2Multiplier.op volume 1 (liftWeight s))

theorem field_weak (hs : 0 ≤ s) (u : Data E) :
    Lp.toTemperedDistribution (field s u) = realize s u := by
  suffices h : 𝓕 (Lp.toTemperedDistribution (field s u)) = 𝓕 (realize s u) by
    simpa only [fourierInv_fourier_eq] using congrArg (fun T : 𝓢'(E,ℂ) => 𝓕⁻ T) h
  change 𝓕 (Lp.toTemperedDistribution
    (𝓕⁻ (L2Multiplier.op volume 1 (liftWeight s) u))) = _
  rw [Lp.fourier_toTemperedDistribution_eq,fourier_fourierInv_eq,realize_fourier]
  ext φ
  rw [smulLeftCLM_apply_apply,Lp.toTemperedDistribution_apply,Lp.toTemperedDistribution_apply]
  apply integral_congr_ae
  filter_upwards [(lift_bound hs).apply_ae u] with ξ hξ
  rw [SchwartzMap.smulLeftCLM_apply_apply (by fun_prop),hξ]
  simp only [smul_eq_mul,liftWeight]
  ring

theorem field_injective (hs : 0 ≤ s) : Function.Injective (field (E:=E) s) := by
  intro u v he
  apply realize_injective s
  rw [← field_weak hs,← field_weak hs,he]

theorem field_test (hs : 0 ≤ s) (φ : 𝓢(E,ℂ)) :
    field s (testData s φ) = φ.toLp 2 := by
  have hi : Function.Injective (Lp.toTemperedDistributionCLM ℂ (volume : Measure E) 2) :=
    LinearMap.ker_eq_bot.mp Lp.ker_toTemperedDistributionCLM_eq_bot
  apply hi
  change Lp.toTemperedDistribution _ = Lp.toTemperedDistribution _
  rw [field_weak hs,realize_testData,Lp.toTemperedDistribution_toLp_eq]

#print axioms field_weak
#print axioms field_test

end NonLocalLib.Kernel.FractionalObservation
