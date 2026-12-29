module
public import NonLocalLib.Application.P18PhysicalControl
public import NonLocalLib.Application.P18EdgeCost
public import NonLocalLib.Kernel.SliceFieldLimit
public import NonLocalLib.Kernel.SliceWindowLimit
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# P18 · The two conventions for the origins of the interacting bonds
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

def origins (whole : Bool) (U : Set (Body 2)) : Set (Body 2) := if whole then univ else U

theorem origins_include (whole : Bool) (U : Set (Body 2)) : U ⊆ origins whole U := by
  cases whole <;> simp [origins]

theorem physical_exact (H : Law f p a b) (hj : Measurable J) (hJ : ∀ r ∈ Icc (0:ℝ) 1, J r ∈ Icc 0 K)
    (hU : IsOpen U) (hb : Bornology.IsBounded U)
    (he : 0 < ε) (u : SliceField U ℝ) (S : Set (Body 2)) :
    ENNReal.ofReal (physicalEnergy U S J f ε u) =
      (transverse 2).potential S 1 J f ε (zeroOutside u) := by
  let P := transverse 2
  let Q := fun A => P.potential A 1 J f ε (zeroOutside u)
  have hm : Monotone Q := fun _ _ h => lintegral_mono_set h
  have hf : Q U ≠ ∞ := by
    rw [show Q U = _ from (stored_exact hb H.toPotential (fun _ h => hJ _ ⟨h.1,h.2.le⟩) he u).symm]
    exact ENNReal.ofReal_ne_top
  have hz (x : Body 2) (hx : x ∉ U) : zeroOutside u x = 0 := indicator_of_notMem hx _
  have h : Q S ≤ 2 * Q U := by
    refine (hm (subset_univ S)).trans ?_
    unfold Q
    rw [← P.bond_count (transverse_even 2) hj H.toPotential.measurable H.origin
      (zero_meas hU u) hU.measurableSet hz]
    exact le_self_add
  have hf' : (2:ℝ≥0∞) * Q U ≠ ∞ := ENNReal.mul_ne_top (by simp) hf
  exact ENNReal.ofReal_toReal (ne_top_of_le_ne_top hf' h)

/-- Either all bonds of the extension, or only those starting in the body. -/
def visibleCost (whole : Bool) (q : Body 2) (O U : Set (Body 2))
    (a b : ℝ) (J : ℝ → ℝ) (w : Body 2 → ℝ) : ℝ≥0∞ :=
  if whole then sectionCost q O a b J w else
    (sectionCost q O a b J w + sectionCost q U a b J w) / 2

theorem outer_control (whole : Bool) (q : Body 2) (O U : Set (Body 2))
    (a b : ℝ) (J : ℝ → ℝ) (w : Body 2 → ℝ) :
    sectionCost q O a b J w ≤ 2 * visibleCost whole q O U a b J w := by
  cases whole
  · simp only [visibleCost,Bool.false_eq_true,↓reduceIte]
    rw [ENNReal.mul_div_cancel (by norm_num) (by simp)]
    exact le_self_add
  simp only [visibleCost,↓reduceIte,two_mul]
  exact le_self_add

#print axioms origins_include
#print axioms physical_exact
#print axioms outer_control

end NonLocalLib.Application.P18.ScalarSections
