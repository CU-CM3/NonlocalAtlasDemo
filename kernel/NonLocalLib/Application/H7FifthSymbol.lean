module

public import NonLocalLib.Application.H7FifthSheet

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# H7 · Holomorphy and sectorial control of the symbol on the Cauchy sheet
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.H7.Fifth
open Real Filter Topology Set MeasureTheory
open scoped NNReal ENNReal
variable {α τ t s r p : ℝ} {x y z : ℂ} {μ : Measure ℝ}
open NonLocalLib.Application.H7Continue (b)
variable {j k m n : ℕ}
open NonLocalLib.Application.H7.OneSided
open NonLocalLib.Application.H9Continue
variable {K d θ δ R : ℝ} {q : ℂ}

theorem no_pole (g : Sector τ δ R θ) (hq : q ∈ sheet τ δ R θ) : 1-q ≠ 0 :=
  sub_ne_zero.mpr (Ne.symm (show q ≠ 1 from g.no_pole hq))

theorem sheet_holomorphic (A : Narrow K d θ) (g : Sector τ δ R θ)
    (ha : 0 < α) (ha' : α < 1) :
    DifferentiableOn ℂ (l1Symbol α τ) (sheet τ δ R θ) := by
  have hc : DifferentiableOn ℂ reciprocalClock (sheet τ δ R θ) :=
    ((differentiableOn_const 1).sub differentiableOn_id).inv fun _ h => no_pole g h
  exact (transform_holomorphic ha ha' g.step 0).comp hc fun _ h => sheet_slit A g h

theorem sheet_wedge (A : Narrow K d θ) (g : Sector τ δ R θ)
    (ha : 0 < α) (ha' : α < 1) (hq : q ∈ sheet τ δ R θ) :
    Wedge K (l1Symbol α τ q) := by
  obtain ⟨u,hu,h⟩ := clock_sheet A g hq
  have hi := atom_integrable ha ha' g.step 0 (sheet_slit A g hq)
  have hj : ∀ᵐ s ∂spectrum α τ, Cone d (-u) (atom 0 (reciprocalClock q) s) := by
    filter_upwards [spectrum_support α τ] with s hs
    rw [zero_value]
    exact (h.move (relax_pos hs).le).inv
  exact (Cone.integrate hi hj).wedge (by rw [abs_neg,hu]) A.size A.tilt

#print axioms sheet_holomorphic
#print axioms sheet_wedge

end NonLocalLib.Application.H7.Fifth
