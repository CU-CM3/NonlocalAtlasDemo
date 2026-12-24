module

public import NonLocalLib.Application.I7Pair
public import NonLocalLib.Kernel.CellBox
public import NonLocalLib.Kernel.ProjectedControl
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Abel
import Mathlib.Tactic.NormNum

@[expose] public section
noncomputable section

open Set MeasureTheory NonLocalLib.Kernel.Optimality
open scoped RealInnerProductSpace InnerProductSpace

namespace NonLocalLib.Application.I7.Approximation

/-!
# I7 · Control errors in terms of independent approximation problems

Both schemes use the same energy trial space. For the fully discrete
scheme the L² projector is genuine averaging on the control cells.
Only one cell approximation is necessary, that of the continuous
adjoint. The variational inequality supplies the estimate for the control.
-/

variable {E H : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace E] [CompleteSpace H]
    (J : E →L[ℝ] H) (F : E) (y : H)
    (V : Submodule ℝ E) [V.HasOrthogonalProjection]
    {W : Submodule ℝ H} [W.HasOrthogonalProjection] {α : ℝ}

def defect (u : E) := ‖u - V.starProjection u‖

def dualScale := ‖J.adjoint - V.starProjection.comp J.adjoint‖

omit [CompleteSpace E] in
theorem best (u : E) {v : E} (h : v ∈ V) :
    defect V u ≤ ‖u-v‖ := by
  rw [defect,Submodule.starProjection_minimal]
  exact ciInf_le (show BddBelow (Set.range (fun x : V => ‖u-(x:E)‖)) from
    ⟨0,by rintro _ ⟨x,rfl⟩; exact norm_nonneg _⟩) ⟨v,h⟩

theorem duality (u : E) :
    ‖J (V.starProjection u) - J u‖ ≤ dualScale J V * defect V u := by
  let e := u - V.starProjection u
  let w := J e
  have j : ⟪e,J.adjoint w - V.starProjection (J.adjoint w)⟫ = ‖w‖^2 := by
    rw [inner_sub_right,V.starProjection_inner_eq_zero _ _ (V.starProjection_apply_mem _),
      sub_zero,J.adjoint_inner_right,real_inner_self_eq_norm_sq]
  have r : ‖J.adjoint w - V.starProjection (J.adjoint w)‖ ≤ dualScale J V * ‖w‖ :=
    (J.adjoint - V.starProjection.comp J.adjoint).le_opNorm _
  rw [norm_sub_rev,← map_sub]
  change ‖w‖ ≤ dualScale J V * ‖e‖
  rcases (norm_nonneg w).eq_or_lt with h|h
  · rw [← h]
    exact mul_nonneg (norm_nonneg _) (norm_nonneg _)
  have l := j.ge.trans ((real_inner_le_norm _ _).trans
    (mul_le_mul_of_nonneg_left r (norm_nonneg e)))
  apply le_of_mul_le_mul_right _ h
  linarith only [l]

def bestScale (z : H) :=
  dualScale J V * max (defect V (state J F z)) (defect V (adjointState J F y z))

def cellScale (α : ℝ) (z : H) (W : Submodule ℝ H) [W.HasOrthogonalProjection] :=
  max ((defect W (J (adjointState J F y z))) / α)
    (2 * defect W (J (adjointState J F y z)))

def errors (z w : H) (r : ℝ) :=
  ‖w-z‖ ≤ r ∧ ‖discrete J F V w - state J F z‖ ≤
    ‖J‖ * r + defect V (state J F z)

theorem estimate {C : Set H} (cl : IsClosed C) (cv : Convex ℝ C)
    (preserve : ∀ z ∈ C, W.starProjection z ∈ C)
    (ha : 0 < α) {z w : H}
    (hz : z ∈ C) (hw : w ∈ C ∩ (W : Set H))
    (exactOpt : IsMinOn (exactCost J F y α) C z)
    (discOpt : IsMinOn (tracking J F y V α) (C ∩ (W : Set H)) w) :
    errors J F V z w (costFactor α (‖J‖^2) *
      max (cellScale J F y α z W) (bestScale J F y V z)) := by
  have l : 0 ≤ dualScale J V := norm_nonneg _
  have e := control J F y V cl cv preserve ha hz hw exactOpt discOpt
    (R := max (cellScale J F y α z W) (bestScale J F y V z))
    ((le_max_left _ _).trans (le_max_left _ _))
    ((le_max_right _ _).trans (le_max_left _ _))
    (((duality J V (state J F z)).trans
      (mul_le_mul_of_nonneg_left (le_max_left _ _) l)).trans (le_max_right _ _))
    (((duality J V (adjointState J F y z)).trans
      (mul_le_mul_of_nonneg_left (le_max_right _ _) l)).trans (le_max_right _ _))
  exact ⟨e,(stateControl J F V).trans
    (add_le_add (mul_le_mul_of_nonneg_left e (norm_nonneg _)) le_rfl)⟩

theorem variational {C : Set H} (cl : IsClosed C) (cv : Convex ℝ C)
    (ha : 0 < α) {z w : H} (hz : z ∈ C) (hw : w ∈ C)
    (exactOpt : IsMinOn (exactCost J F y α) C z)
    (discOpt : IsMinOn (tracking J F y V α) C w) :
    errors J F V z w (costFactor α (‖J‖^2) * bestScale J F y V z) := by
  have h := estimate J F y V (W := ⊤) cl cv (fun _ h => by simpa [Submodule.starProjection_top] using h) ha hz
    (w := w) ⟨hw,Submodule.mem_top⟩ exactOpt (by simpa using discOpt)
  have b : 0 ≤ bestScale J F y V z :=
    mul_nonneg (norm_nonneg _) ((norm_nonneg _).trans (le_max_left _ _))
  simpa [cellScale,defect,Submodule.starProjection_top,max_eq_right b] using h

theorem continuousUnique {C : Set H} (ne : C.Nonempty) (cl : IsClosed C)
    (cv : Convex ℝ C) (ha : 0 < α) :
    ∃! z, z ∈ C ∧ IsMinOn (exactCost J F y α) C z := by
  have e : tracking J F y ⊤ α = exactCost J F y α := by
    ext z
    simp [tracking,discrete,exactCost,Submodule.starProjection_top]
  rw [← e]
  exact unique J F y ⊤ ne cl cv ha

section Box

variable {X ι : Type*} [MeasurableSpace X] {μ : Measure X} [IsFiniteMeasure μ]
    {A : ι → Set X} [Countable ι] {a b : ℝ}
    {W : Submodule ℝ (Lp ℝ 2 μ)} [W.HasOrthogonalProjection]

theorem feasible (cells : Cells μ A W) (hab : a < b) :
    (box μ a b ∩ (W : Set (Lp ℝ 2 μ))).Nonempty := by
  obtain ⟨z,hz⟩ := box_nonempty (μ := μ) hab.le
  exact ⟨W.starProjection z,cells.project hz,W.starProjection_apply_mem z⟩

-- claim: I7-result-1@2
/-- Section 4. Construct all three minimizers with the full background
load. The errors of the variational method involve two energy-space
best approximations and a dual scale. The control-cell method adds
only the cell approximation of the continuous adjoint. Both estimates
include the state at the newly computed control. -/
theorem both (I : E →L[ℝ] Lp ℝ 2 μ) (target : Lp ℝ 2 μ) (cells : Cells μ A W)
    (hab : a < b) (ha : 0 < α) :
    ∃ z g w, (z ∈ box μ a b ∧ IsMinOn (exactCost I F target α) (box μ a b) z) ∧
      (g ∈ box μ a b ∧ IsMinOn (tracking I F target V α) (box μ a b) g) ∧
      (w ∈ box μ a b ∩ (W : Set (Lp ℝ 2 μ)) ∧
        IsMinOn (tracking I F target V α) (box μ a b ∩ (W : Set (Lp ℝ 2 μ))) w) ∧
      errors I F V z g (costFactor α (‖I‖^2) * bestScale I F target V z) ∧
      errors I F V z w (costFactor α (‖I‖^2) *
        max (cellScale I F target α z W) (bestScale I F target V z)) := by
  have ne := box_nonempty (μ := μ) hab.le
  have cl := box_closed μ a b
  have cv := box_convex μ a b
  obtain ⟨z,hz,_⟩ := continuousUnique I F target ne cl cv ha
  obtain ⟨g,hg,_⟩ := unique I F target V ne cl cv ha
  obtain ⟨w,hw,_⟩ := unique I F target V (feasible cells hab)
    (cl.inter (projectedClosed W)) (cv.inter W.convex) ha
  exact ⟨z,g,w,hz,hg,hw,variational I F target V cl cv ha hz.1 hg.1 hz.2 hg.2,
    estimate I F target V cl cv (fun _ h => cells.project h) ha hz.1 hw.1 hz.2 hw.2⟩

#print axioms both

end Box

end NonLocalLib.Application.I7.Approximation
end
