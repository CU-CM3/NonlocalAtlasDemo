module
public import NonLocalLib.Application.P18SelectedForce
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# P18 · Scaled stress with an explicit start-point mask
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

def directed (S : Set (Body 2)) (p : ℝ → ℝ) (ε : ℝ)
    (w : Body 2 → ℝ) (ξ : Body 2) :=
  S.indicator (fun x => forceAt (transverse 2) p ε w (ξ,x))

theorem scaled_force (H : Law f p a b) (k : Radial) (u : SliceField U ℝ)
    (S : Set (Body 2)) (ξ x : Body 2) :
    selected S H k u (k.ε • ξ,x) / Real.sqrt ‖k.ε • ξ‖ =
      directed S p k.ε (zeroOutside u) ξ x := by
  by_cases hx : x ∈ S
  · rw [selected,indicator_of_mem (show (k.ε • ξ,x) ∈ univ ×ˢ S from ⟨trivial,hx⟩),
      directed,indicator_of_mem hx]
    have he := k.radius
    have ha := physical_strain_sq k u (ξ,x)
    have hb := physical_strain k u (ξ,x)
    dsimp only at ha hb ⊢
    simp only [squareLaw,forceAt,stress]
    rw [ha,hb]
    by_cases hξ : ξ = 0
    · simp [hξ,chord,transverse]
    have hpos := norm_pos_iff.mpr hξ
    rw [norm_smul,Real.norm_of_nonneg he.le,radius,ite_eq_right hξ]
    field_simp

  have h : (k.ε • ξ,x) ∉ univ ×ˢ S := fun h => hx h.2
  rw [selected,indicator_of_notMem h,zero_div,directed,indicator_of_notMem hx]

#print axioms scaled_force

end NonLocalLib.Application.P18.ScalarSections
