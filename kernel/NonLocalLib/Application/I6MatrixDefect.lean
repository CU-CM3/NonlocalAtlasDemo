module

public import NonLocalLib.Application.I6SmoothAtoms
public import NonLocalLib.Application.I6HessianRows
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# I6 · A variable principal part tested against the Laplacian

The coefficient may vary independently in each entry. The difference between the two pairings costs one derivative of a coefficient and only one derivative of the trial in the lower-order factor.
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.I6.Graded.Fifth

open MeasureTheory Set Filter Topology
open scoped RealInnerProductSpace
open Metric NonLocalLib.Kernel BoxFlux
open H7Continue Reference
open scoped NNReal ContDiff

variable {d N : ℕ} {h C A ρ : ℝ}
    {ι σ : Type*} [Fintype ι] [DecidableEq ι]
    {T : Board d h C N ι σ}
variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    {B : Base (Lp ℝ 2 (baseVol T)) F}
local notation "dx" => NonLocalLib.Kernel.BoxFlux.deriv
namespace Form.Entries
variable {D : Form T B A} (M : D.Entries) {E : Axes d}
    {f : Field d} (p : E.Test f.u) (hx : E.region T)

def contraction (f : Field d) (x : Plane d) :=
  ∑ j, ∑ k, M.a j k x * dx j (dx k f.u) x

def rowCost (f : Field d) (i j k : Fin d) (x : Plane d) :=
  M.a j k x * (dx i (dx k f.u) x * dx i (dx j f.u) x)

def diagCost (f : Field d) (i j k : Fin d) (x : Plane d) :=
  M.a j k x * (dx j (dx k f.u) x * dx i (dx i f.u) x)

include p

theorem row_cont (i j k : Fin d) : Continuous (M.rowCost f i j k) :=
  (M.lip j k).continuous.mul ((p.second i k).mul (p.second i j))

theorem diagonal_cont (i j k : Fin d) : Continuous (M.diagCost f i j k) :=
  (M.lip j k).continuous.mul ((p.second j k).mul (p.second i i))

theorem contraction_cont : Continuous (M.contraction f) :=
  continuous_finsetSum _ fun j _ => continuous_finsetSum _ fun k _ =>
    (M.lip j k).continuous.mul (p.second j k)

include hx in
theorem term (i j k : Fin d) :
    (∫ x, M.rowCost f i j k x ∂baseVol T) ≤
      (∫ x, M.diagCost f i j k x ∂baseVol T) +
       2*M.l*mass T (traceD f.u)*‖readField T f.cgrad‖ := by
  have hh := p.minor_bound hx (M.lip j k) i j k
  have he : (∫ x, M.diagCost f i j k x ∂baseVol T) - (∫ x, M.rowCost f i j k x ∂baseVol T) =
      ∫ x, M.a j k x * (dx i (dx i f.u) x * dx j (dx k f.u) x -
        dx j (dx i f.u) x * dx i (dx k f.u) x) ∂baseVol T := by
    rw [← integral_sub (onBase T (M.diagonal_cont p i j k)) (onBase T (M.row_cont p i j k))]
    apply integral_congr_ae
    filter_upwards with x
    rw [rowCost,diagCost,commute p.regular j i]
    ring
  rw [← he] at hh
  have hr := mul_le_mul_of_nonneg_left (mul_le_mul
    (add_le_add (p.entry hx i i) (p.entry hx j i)) (slope_mass T f k)
    (mass_nn T _) (add_nonneg (mass_nn T _) (mass_nn T _))) M.l.coe_nonneg
  linarith only [(abs_le.mp hh).1,hr]

#print axioms term

end Form.Entries

end NonLocalLib.Application.I6.Graded.Fifth
