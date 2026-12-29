module
public import NonLocalLib.Kernel.DirectionTest
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# One exceptional set of base points for each test
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Kernel.Slicing
open MeasureTheory Filter Topology Set Metric
open scoped ENNReal NNReal RealInnerProductSpace
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {e : E}
open Module
variable {k : ℕ}
variable {n : E} {J T : Set E} {N : E → E} {A : ℝ}
open NonLocalLib.Kernel.SliceLimit (Test jumps)
open scoped ContDiff
variable {a b : ℝ} {D : Set E} {w f g : E → ℝ}

theorem compact_weight {v : Screen e → ℝ} {p : Screen e → ℝ} (hp : Integrable p volume)
    (hv : Continuous v) (hc : HasCompactSupport v) :
    Integrable (fun z => v z * p z) volume := by
  obtain ⟨M,hb⟩ := hc.exists_bound_of_continuous hv
  exact hp.bdd_mul hv.aestronglyMeasurable (Eventually.of_forall hb)

theorem test_zero (U : Set (Screen e)) (hu : IsOpen U) {A B C : Screen e → ℝ}
    (ha : Integrable A volume) (hb : Integrable B volume) (hc : Integrable C volume)
    (h : ∀ v : Screen e → ℝ, ContDiff ℝ 1 v → HasCompactSupport v → tsupport v ⊆ U →
      -(∫ z, v z * A z) = (∫ z, v z * B z) + ∫ z, v z * C z) :
    ∀ᵐ z : Screen e ∂volume, z ∈ U → -A z = B z + C z := by
  have hi : Integrable (fun z => A z + B z + C z) volume := (ha.add hb).add hc
  have hz : ∀ᵐ z ∂volume, z ∈ U → A z + B z + C z = 0 := by
    apply hu.ae_eq_zero_of_integral_contDiff_smul_eq_zero hi.integrableOn.locallyIntegrableOn
    intro v hv hV hs
    have hh := h v (hv.of_le (by simp)) hV hs
    have ha' := compact_weight ha hv.continuous hV
    have hb' := compact_weight hb hv.continuous hV
    have hc' := compact_weight hc hv.continuous hV
    have hab : Integrable (fun z => v z * A z + v z * B z) volume := ha'.add hb'
    simp only [smul_eq_mul,mul_add]
    rw [integral_add hab hc',integral_add ha' hb']
    linarith
  filter_upwards [hz] with z hz hU
  linarith [hz hU]

#print axioms compact_weight
#print axioms test_zero

end NonLocalLib.Kernel.Slicing
