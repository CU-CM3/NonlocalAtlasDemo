module
public import NonLocalLib.Application.P18PhysicalStrain
public import NonLocalLib.Application.P18PhysicalScale
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# P18 · The first variation for a specified set of bond starting points
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.P18.ScalarSections
open MeasureTheory Filter Topology Set Metric
open scoped ENNReal NNReal RealInnerProductSpace
open NonLocalLib.Kernel.SliceLimit NonLocalLib.Kernel.BondPassage
open NonLocalLib.Kernel.FractureScale NonLocalLib.Kernel.Trajectory
open NonLocalLib.Application.P18P19.BondFlow
variable {U S : Set (Body 2)} {φ : Body 2 → ℝ} {G : Body 2 → Body 2} {q : Body 2}
variable {f p J : ℝ → ℝ} {a b K C M B ε T ρ t : ℝ} {δ : ℕ → ℝ}
variable {u v g : SliceField U ℝ} {z : ℕ → SliceField U ℝ}

/-- For S = U this is (1.5). S = univ counts both directions at the exterior. -/
def physicalEnergy (U S : Set (Body 2)) (J f : ℝ → ℝ) (ε : ℝ) (u : SliceField U ℝ) :=
  ((transverse 2).potential S 1 J f ε (zeroOutside u)).toReal

def reaction (hU : IsOpen U) (S : Set (Body 2)) (H : Law f p a b) (k : Radial)
    (u : SliceField U ℝ) :=
  (squareLaw H).gradient ((Antiplane.bonds k).operator hU.measurableSet S) u

theorem physical_energy (hU : IsOpen U) (S : Set (Body 2)) (H : Law f p a b) (k : Radial) :
    physicalEnergy U S k.J f k.ε =
      (squareLaw H).energy ((Antiplane.bonds k).operator hU.measurableSet S) := by
  funext u
  rw [Interaction.energy,physical_scale,physicalEnergy,
    ← cost_integral _ H.toPotential k.radius _ k.meas (zero_meas hU u) S,
    ← integral_eq_lintegral_of_nonneg_ae (.of_forall
      (cost_nonneg (transverse 2) H.toPotential k.radius (zeroOutside u)))
      (cost_meas _ H.toPotential (zero_meas hU u) k.ε).aestronglyMeasurable]
  exact integral_congr_ae (.of_forall fun y => by
    simp only [squareLaw,physical_strain_sq,costAt,loadCost])

theorem physical_derivative (hU : IsOpen U) (S : Set (Body 2)) (H : Law f p a b)
    (k : Radial) (u : SliceField U ℝ) :
    HasFDerivAt (physicalEnergy U S k.J f k.ε)
      (innerSL ℝ (reaction hU S H k u)) u := by
  rw [physical_energy hU S H k]
  exact (squareLaw H).energyDiff _ _

theorem reaction_pair (hU : IsOpen U) (S : Set (Body 2)) (H : Law f p a b)
    (k : Radial) (u v : SliceField U ℝ) :
    ⟪reaction hU S H k u,v⟫ =
      ∫ y, forceAt (transverse 2) p k.ε (zeroOutside u) y *
        chord (transverse 2) k.ε (zeroOutside v) y
          ∂(bondMeasure 2 1 k.J).prod (volume.restrict S) := by
  rw [reaction,Interaction.force,physical_scale]
  exact integral_congr_ae (.of_forall (physical_product H k u v))

#print axioms physical_energy
#print axioms physical_derivative
#print axioms reaction_pair

end NonLocalLib.Application.P18.ScalarSections
