module
public import NonLocalLib.Application.P18PhysicalEnergy
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# P18 · Comparison for any exterior set of allowed origins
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

theorem physical_compare (H : Potential f a b) (hj : Measurable J) (hJ : ∀ r ∈ Icc (0:ℝ) 1, J r ∈ Icc 0 K)
    (hU : IsOpen U) (hb : Bornology.IsBounded U) (hS : U ⊆ S)
    (he : 0 < ε) (u : SliceField U ℝ) :
    stored U J f ε u ≤ physicalEnergy U S J f ε u ∧
      physicalEnergy U S J f ε u ≤ 2 * stored U J f ε u := by
  let P := transverse 2
  let Q := fun A => P.potential A 1 J f ε (zeroOutside u)
  have hm : Monotone Q := fun _ _ h => lintegral_mono_set h
  have hf : Q U ≠ ∞ := by
    rw [show Q U = _ from (stored_exact hb H (fun _ h => hJ _ ⟨h.1,h.2.le⟩) he u).symm]
    exact ENNReal.ofReal_ne_top
  have hz (x : Body 2) (hx : x ∉ U) : zeroOutside u x = 0 := indicator_of_notMem hx _
  have h : Q S ≤ 2 * Q U := by
    refine (hm (subset_univ S)).trans ?_
    unfold Q
    rw [← P.bond_count (transverse_even 2) hj H.measurable H.origin
      (zero_meas hU u) hU.measurableSet hz]
    exact le_self_add
  have hf' : (2:ℝ≥0∞) * Q U ≠ ∞ := ENNReal.mul_ne_top (by simp) hf
  refine ⟨ENNReal.toReal_mono (ne_top_of_le_ne_top hf' h) (hm hS),?_⟩
  refine (ENNReal.toReal_mono hf' h).trans_eq ?_
  rw [ENNReal.toReal_mul,ENNReal.toReal_ofNat]
  rfl

#print axioms physical_compare

end NonLocalLib.Application.P18.ScalarSections
