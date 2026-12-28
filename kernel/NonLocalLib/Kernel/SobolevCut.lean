module

public import NonLocalLib.Kernel.SobolevSupport
public import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FunProp

/-!
# Interior testing in the physical L² space

Cutting off after Bessel synthesis is exact on the closed interior
trial space. Testing against that space detects every interior field.
-/

@[expose] public section
noncomputable section
open MeasureTheory FourierTransform TemperedDistribution Real Set Filter Topology
open scoped SchwartzMap ComplexConjugate ContDiff
namespace NonLocalLib.Kernel.FractionalObservation
open RadialDerivative
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {s : ℝ} {U W : Set E}

open scoped Classical

def restrictField (s : ℝ) (U : Set E) : Data E →L[ℂ] Data E :=
  (cut U).comp (field s)

theorem inside (hs : 0 ≤ s) (hU : MeasurableSet U) (w : space s U) :
    restrictField s U w = field s w := by
  apply Lp.ext
  filter_upwards [cut_ae hU (field s w),support_field hs hU w] with x he hx
  change cut U (field s w) x = _
  rw [he]
  split
  · rfl
  · exact (hx ‹_›).symm

theorem outside (hs : 0 ≤ s) (hU : MeasurableSet U) (hW : MeasurableSet W)
    (hd : Disjoint U W) (w : space s W) : restrictField s U w = 0 := by
  apply Lp.ext
  filter_upwards [cut_ae hU (field s w),support_field hs hW w,
    Lp.coeFn_zero ℂ 2 (volume : Measure E)] with x he hx hz
  change cut U (field s w) x = _
  rw [he,hz,Pi.zero_apply]
  split
  · exact hx (Set.disjoint_left.mp hd ‹_›)
  · rfl

theorem interior_test (hs : 0 ≤ s) (ho : IsOpen U) (y : Data E)
    (h : ∀ w : space s U, inner ℂ (restrictField s U w) y = 0) :
    ∀ᵐ z, z ∈ U → y z = 0 := by
  apply ho.ae_eq_zero_of_integral_contDiff_smul_eq_zero
    (((Lp.memLp y).locallyIntegrable (by norm_num)).locallyIntegrableOn _)
  intro q hd hc ht
  have hg₁ : HasCompactSupport (Complex.ofRealCLM ∘ q) := hc.comp_left rfl
  have hg₂ : ContDiff ℝ ∞ (Complex.ofRealCLM ∘ q) := by fun_prop
  let φ := hg₁.toSchwartzMap hg₂
  have hp : tsupport φ ⊆ U := by
    apply Subset.trans _ ht
    apply closure_mono
    intro x hx
    change (q x : ℂ) ≠ 0 at hx
    exact fun e => hx (by rw [show q x = 0 from e,Complex.ofReal_zero])
  let w : space s U := ⟨_,test_mem s (φ := φ) ⟨hg₁,hp⟩⟩
  have he := h w
  rw [inside hs ho.measurableSet] at he
  change inner ℂ (field s (testData s φ)) y = 0 at he
  rw [field_test hs,L2.inner_def] at he
  refine Eq.trans (integral_congr_ae ?_) he
  filter_upwards [φ.coeFn_toLp (p := 2) two_ne_zero volume] with x hx
  rw [hx,RCLike.inner_apply]
  change q x • y x = y x * conj (q x : ℂ)
  rw [Complex.conj_ofReal,Complex.real_smul,mul_comm]

#print axioms interior_test
#print axioms outside

end NonLocalLib.Kernel.FractionalObservation
