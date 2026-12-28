module

public import NonLocalLib.Kernel.BesselEmbedding
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FunProp

/-!
# Physical support of the trial space

The closure of compactly supported test fields in Bessel coordinates
still vanishes almost everywhere off the open set itself. This also
covers exteriors which have a boundary of positive measure.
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

open scoped Classical

def mask (U : Set E) : E → ℂ := U.indicator fun _ => (1:ℂ)

omit [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [BorelSpace E] in
theorem mask_bound (hU : MeasurableSet U) :
    L2Multiplier.Bound 1 (mask U) where
  nonneg := zero_le_one
  measurable := measurable_const.indicator hU
  le x := by
    by_cases hx : x ∈ U
    · simp [mask,hx]
    simp [mask,hx]

def cut (U : Set E) : Data E →L[ℂ] Data E :=
  L2Multiplier.op volume 1 (mask U)

theorem cut_ae (hU : MeasurableSet U) (v : Data E) :
    ∀ᵐ x ∂volume, cut U v x = if x ∈ U then v x else 0 := by
  filter_upwards [(mask_bound hU).apply_ae v] with x hx
  unfold cut
  rw [hx]
  by_cases hx' : x ∈ U <;> simp [mask,hx']

theorem support_field (hs : 0 ≤ s) (hU : MeasurableSet U) (v : space s U) :
    ∀ᵐ x ∂volume, x ∉ U → field s v x = 0 := by
  let L : Data E →L[ℂ] Data E := (cut Uᶜ).comp (field s)
  have hv : space s U ≤ L.ker := by
    apply Submodule.topologicalClosure_minimal _ _ L.isClosed_ker
    rw [Submodule.span_le]
    rintro x ⟨φ,hφ,rfl⟩
    change cut Uᶜ (field s (testData s φ)) = 0
    rw [field_test hs]
    apply Lp.ext
    filter_upwards [cut_ae hU.compl (φ.toLp 2),φ.coeFn_toLp (p:=2) two_ne_zero volume,
      Lp.coeFn_zero ℂ 2 (volume : Measure E)] with x he hp hz
    rw [he,hp,hz]
    rw [Pi.zero_apply]
    split
    · rename_i he'
      by_contra ne
      exact he' (hφ.2 (subset_tsupport _ ne))
    · rfl
  have he : cut Uᶜ (field s v) = 0 := hv v.property
  filter_upwards [cut_ae hU.compl (field s v),
    Lp.coeFn_zero ℂ 2 (volume : Measure E)] with x hx h0 h
  rwa [he,h0,ite_eq_left (show x ∈ Uᶜ from h),eq_comm] at hx

#print axioms support_field

end NonLocalLib.Kernel.FractionalObservation
