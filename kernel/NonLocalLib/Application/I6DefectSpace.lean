module
public import NonLocalLib.Application.I6DefectSize
public import NonLocalLib.Application.I6DefectMesh
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# I6 · Cost of an optional exceptional-space enrichment

Adjoining the exceptional responses changes the numerical space. This lemma is a comparison, not verification of an unmodified discretization.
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
namespace Form

open Coordinates Hats
variable [CompleteSpace F] (D : Form T B A) (U : Submodule ℝ F)

def augmented : Submodule ℝ F := U ⊔ D.exceptional

variable [FiniteDimensional ℝ U] [FiniteDimensional ℝ D.loadsᗮ]

instance finite_exceptional : FiniteDimensional ℝ D.exceptional := by
  unfold exceptional
  infer_instance

instance finite_augmented : FiniteDimensional ℝ (D.augmented U) := by
  unfold augmented
  infer_instance

theorem added_dimension :
    Module.finrank ℝ (D.augmented U) ≤ Module.finrank ℝ U + Module.finrank ℝ D.loadsᗮ := by
  have ht := Submodule.finrank_sup_add_finrank_inf_eq U D.exceptional
  have hn : Module.finrank ℝ D.exceptional ≤ Module.finrank ℝ D.loadsᗮ :=
    Submodule.finrank_map_le _ _
  unfold augmented
  exact (Nat.le_add_right _ _).trans (ht.trans_le (Nat.add_le_add_left hn _))

theorem amended_cost (κ : ℝ) (M : ℕ) :
    gridCost D (D.augmented U) κ M = linearSize (costFactor A) C d N * κ := by
  have hz := (D.zero_defect (D.augmented U)).mpr (show D.exceptional ≤ U ⊔ D.exceptional from le_sup_right)
  rw [gridCost,hz,mul_zero,add_zero]

omit [FiniteDimensional ℝ U] [FiniteDimensional ℝ D.loadsᗮ] in
theorem minimal_enlargement {V : Submodule ℝ F} [FiniteDimensional ℝ V]
    (hu : U ≤ V) : D.augmented U ≤ V ↔ D.defect V = 0 := by
  rw [D.zero_defect,augmented,sup_le_iff]
  exact and_iff_right hu

#print axioms added_dimension
#print axioms amended_cost
#print axioms minimal_enlargement

end Form

end NonLocalLib.Application.I6.Graded.Fifth
