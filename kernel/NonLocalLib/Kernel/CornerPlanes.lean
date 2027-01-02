module

public import NonLocalLib.Kernel.CornerSubdivision
public import NonLocalLib.Kernel.PlaneMesh
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FinCases

/-!
# Exact supporting planes of the corner triangulation

Use inward unit normals. The same unoriented directions recur at every
scale. Midpoints certify that none of the three lines is repeated.
-/

@[expose] public section
noncomputable section

namespace NonLocalLib.Kernel.Corner

open Real Filter Topology Metric Set
open scoped ENNReal NNReal RealInnerProductSpace Classical

open NonLocalLib.Kernel.Slicing

theorem dot_pt (a b : ℝ) (x : Plane) : ⟪pt a b,x⟫ = a*x 0+b*x 1 := by
  rw [PiLp.inner_apply,Fin.sum_univ_two]
  simp only [pt_x,pt_y,Real.inner_apply]

def raw : Shape → Fin 3 → Plane
  | .tip => ![pt 1 0,pt 0 1,-pt 1 1]
  | .outer => ![pt 0 1,pt 2 1,-pt 1 1]
  | .innerRing => ![pt 1 0,pt 1 1,-pt 2 1]

def shift : Shape → ℝ → Fin 3 → ℝ
  | .tip,r => ![0,0,-r]
  | .outer,r => ![0,r,-r]
  | .innerRing,r => ![0,r/2,-r]

def middle : Shape → ℝ → Fin 3 → Plane
  | .tip,r => ![pt 0 (r/2),pt (r/2) 0,pt (r/2) (r/2)]
  | .outer,r => ![pt (3*r/4) 0,pt (r/4) (r/2),pt (r/2) (r/2)]
  | .innerRing,r => ![pt 0 (3*r/4),pt (r/4) (r/4),pt (r/4) (r/2)]

theorem raw_pos (j : Shape) (i : Fin 3) : 0 < ‖raw j i‖ := by
  apply norm_pos_iff.mpr
  intro h
  have hv : raw j i 0 = 0 ∧ raw j i 1 = 0 := by rw [h]; exact ⟨rfl,rfl⟩
  cases j <;> fin_cases i <;> norm_num [raw] at hv

theorem linear_description (j : Shape) (r : ℝ) (p : Plane) :
    p ∈ tile j r ↔ ∀ i, shift j r i ≤ ⟪raw j i,p⟫ := by
  have all (P : Fin 3 → Prop) : (∀ i, P i) ↔ P 0 ∧ P 1 ∧ P 2 := by
    refine ⟨fun h => ⟨h _,h _,h _⟩,fun h i => ?_⟩
    fin_cases i
    · exact h.1
    · exact h.2.1
    exact h.2.2
  rw [all]
  cases j <;> simp [tile,shift,raw,inner_neg_left,dot_pt]

theorem touches (j : Shape) (r : ℝ) (i : Fin 3) :
    ⟪raw j i,middle j r i⟫ = shift j r i := by
  cases j <;> fin_cases i <;> norm_num [raw,middle,shift,inner_neg_left,dot_pt] <;> ring

theorem different (j : Shape) {r : ℝ} (hr : 0 < r) (i k : Fin 3) (h : i ≠ k) :
    ⟪raw j k,middle j r i⟫ ≠ shift j r k := by
  fin_cases i <;> fin_cases k <;> try exact False.elim (h rfl)
  all_goals
    cases j <;> norm_num [raw,middle,shift,inner_neg_left,dot_pt] <;> intro e <;> linarith

def walls (j : Shape) {r : ℝ} (hr : 0 < r) : Walls (tile j r) (Fin 3) where
  normal i := ‖raw j i‖⁻¹ • raw j i
  offset i := ‖raw j i‖⁻¹ * shift j r i
  unit i := by
    rw [norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
      inv_mul_cancel₀ (raw_pos j i).ne']
  cell p := by
    rw [linear_description]
    apply forall_congr'
    intro i
    rw [real_inner_smul_left,mul_le_mul_iff_right₀ (inv_pos.mpr (raw_pos j i))]
  uniquePlanes i k h := by
    refine ⟨middle j r i,?_,?_⟩
    · rw [real_inner_smul_left,touches]
    rw [real_inner_smul_left,ne_eq,mul_right_inj' (inv_ne_zero (raw_pos j k).ne')]
    exact different j hr i k h

theorem face_iff {j : Shape} {r : ℝ} {p : Plane} (hr : 0 < r) (i : Fin 3) :
    p ∈ (walls j hr).face i ↔ p ∈ tile j r ∧ ⟪raw j i,p⟫ = shift j r i := by
  change _ ∧ ⟪‖raw j i‖⁻¹ • raw j i,p⟫ = ‖raw j i‖⁻¹ * shift j r i ↔ _
  rw [real_inner_smul_left,mul_right_inj' (inv_ne_zero (raw_pos j i).ne')]

#print axioms walls
#print axioms face_iff

end NonLocalLib.Kernel.Corner
