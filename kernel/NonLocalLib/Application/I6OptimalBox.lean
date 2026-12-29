module
public import NonLocalLib.Application.I6OptimalLimit
public import NonLocalLib.Kernel.UniformBox
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# I6 · one constant admissible box for all truncation heights
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.I6.Graded.Slab
open scoped RealInnerProductSpace
open MeasureTheory Filter Set Topology
open scoped ENNReal NNReal
open NonLocalLib.Kernel.Energy NonLocalLib.Kernel.Extension
open NonLocalLib.Kernel.Optimality Real Mesh
variable {H F E : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {B : Base H F} {s Y h K L γ R : ℝ} {M : ℕ}


variable {X : Type*} [MeasurableSpace X] {ν : Measure X} [CompleteSpace F]

-- claim: I6-t5-16@1
/-- With unit penalty, a desired trace in the weak elliptic domain
and essentially bounded weak solutions, the exact filtered controls
are feasible in a single constant box for every height. No uniform
elliptic bound is assumed. This treats only the reference optimum. -/
theorem uniform_filtered (B : Base (Lp ℝ 2 ν) F) (g : Lp ℝ 2 ν)
    (hg : boundedOutputs (B.inc.comp B.inc.adjoint)) :
    let x := B.inc (B.inc.adjoint g)
    ∃ A > (0:ℝ), ∀ (Y : ℝ) (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
      [CompleteSpace E] (D : Slab B E s Y),
      let K := NonLocalLib.Kernel.Optimality.box ν (-A) A
      let J := NonLocalLib.Kernel.Optimality.cost (state D.J) x 1
      let r := D.filterOp x
      r ∈ K ∧ IsMinOn J K r ∧ (∀ w ∈ K, IsMinOn J K w → w = r) ∧
        ∃ z, ‖z‖ ≤ 1/2*‖g‖ ∧ B.inc (B.inc.adjoint z) = r := by
  intro x
  obtain ⟨A,ha,ok⟩ := uniform_box _ hg (by positivity : (0:ℝ) ≤ 1/2*‖g‖)
  exact ⟨A,ha,fun Y E _ _ _ D => D.filter_minimum g _ ok⟩

#print axioms uniform_filtered

end NonLocalLib.Application.I6.Graded.Slab
