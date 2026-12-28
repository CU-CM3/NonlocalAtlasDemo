module

public import NonLocalLib.Application.I6FifthSup
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Pulling back the order on L² to ordinary H¹
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.I6.Graded.Fifth
open MeasureTheory Filter Topology Set Metric
open scoped ENNReal NNReal RealInnerProductSpace
open H7Continue Reference
variable {d N : ℕ} {h C A ρ : ℝ}
    {ι σ : Type*} [Fintype ι] [DecidableEq ι]
    {T : Board d h C N ι σ}
variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    {B : Base (Lp ℝ 2 (baseVol T)) F}
variable {τ : Measure (Plane d)} [IsFiniteMeasure τ]
    {G : Type*} [NormedAddCommGroup G] [InnerProductSpace ℝ G] [CompleteSpace G]
namespace Ordinary
variable (O : Ordinary T τ G)

@[instance_reducible] def lattice : Lattice G := by
  let _ : LE G := ⟨fun x y => O.val x ≤ O.val y⟩
  let _ : LT G := ⟨fun x y => O.val x < O.val y⟩
  let _ : Max G := ⟨fun x y => (O.join_exists x y).choose⟩
  let _ : Min G := ⟨fun x y => (O.meet_exists x y).choose⟩
  exact Function.Injective.lattice _ O.injective (by intros; rfl) (by intros; rfl)
    (fun x y => (O.join_exists x y).choose_spec.1)
    (fun x y => (O.meet_exists x y).choose_spec.1)

theorem sup_properties (u v : G) :
    letI := O.lattice
    (∀ᵐ x ∂baseVol T, O.val (u ⊔ v) x = max (O.val u x) (O.val v x)) ∧
      O.trace (u ⊔ v) = O.trace u ⊔ O.trace v ∧
      ‖u ⊔ v‖^2 ≤ ‖u‖^2 + ‖v‖^2 := by
  let _ := O.lattice
  have hv : O.val (u ⊔ v) = O.val u ⊔ O.val v := (O.join_exists u v).choose_spec.1
  refine ⟨?_,(O.join_exists u v).choose_spec.2⟩
  rw [hv]
  exact Lp.coeFn_sup _ _

theorem inf_properties (u v : G) :
    letI := O.lattice
    (∀ᵐ x ∂baseVol T, O.val (u ⊓ v) x = min (O.val u x) (O.val v x)) ∧
      O.trace (u ⊓ v) = O.trace u ⊓ O.trace v ∧
      ‖u ⊓ v‖^2 ≤ ‖u‖^2 + ‖v‖^2 := by
  let _ := O.lattice
  have hv : O.val (u ⊓ v) = O.val u ⊓ O.val v := (O.meet_exists u v).choose_spec.1
  refine ⟨?_,(O.meet_exists u v).choose_spec.2⟩
  rw [hv]
  exact Lp.coeFn_inf _ _

#print axioms sup_properties
#print axioms inf_properties

end Ordinary

end NonLocalLib.Application.I6.Graded.Fifth
