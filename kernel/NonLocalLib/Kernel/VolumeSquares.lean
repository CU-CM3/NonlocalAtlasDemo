module
public import NonLocalLib.Kernel.ReadEnergy
public import NonLocalLib.Kernel.SliceChord
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Disintegrating the quadratic part, without assuming finite energy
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

variable {D : Set E} {F : E → ℝ}
def bulkMass (D : Set E) (F : E → ℝ) := ∫⁻ x in D, ENNReal.ofReal (F x ^ 2)

theorem bulk_split (he : ‖e‖ = 1) (hD : IsOpen D) (hF : IntegrableOn F D) :
    (∫⁻ z : Screen e, squareCost (chord D e z) (F ∘ point e z)) = bulkMass D F := by
  let R (x : E) := ENNReal.ofReal ((D.indicator F x)^2)
  have hm : AEMeasurable R volume :=
    ((hF.integrable_indicator hD.measurableSet).aemeasurable.pow_const 2).ennreal_ofReal
  have hh : D.indicator (fun x => ENNReal.ofReal (F x ^ 2)) = R := by
    funext x
    by_cases h : x ∈ D <;> simp [R,h]
  rw [bulkMass,← lintegral_indicator hD.measurableSet,hh,
    ← (frame_volume he).lintegral_comp' hm,lintegral_prod_symm (fun p => R (frame he p))
      (hm.comp_quasiMeasurePreserving (frame_volume he).quasiMeasurePreserving)]
  apply lintegral_congr
  intro z
  rw [squareCost,chord,← lintegral_indicator (hD.preimage (isometry_point he z).continuous).measurableSet]
  apply lintegral_congr
  intro t
  rw [frame_apply,← hh]
  rfl

#print axioms bulk_split

end NonLocalLib.Kernel.Slicing
