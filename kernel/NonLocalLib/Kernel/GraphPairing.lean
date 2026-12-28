module

public import NonLocalLib.Kernel.GraphCoordinates
public import NonLocalLib.Kernel.SpectralResidual
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.GCongr

/-! # Exact conversion of the Euclidean pairing to an empirical edge sum -/

@[expose] public section
noncomputable section
namespace NonLocalLib.Kernel.RadialGraph
open MeasureTheory Filter Topology Module VariationalSpectrum GraphOperator

open scoped RealInnerProductSpace ENNReal
variable {I X : Type*} [Fintype I] {w : I → I → ℝ}

theorem coords_pairing (hs : ∀ i j, w i j = w j i)
    (d : I → ℝ) (x : I → X) (u : X → ℝ) :
    2 * ⟪op w d (coords x u),coords x u⟫ =
      (∑ i, ∑ j, w i j * (d i * u (x i)-d j * u (x j))^2) / (Fintype.card I : ℝ) := by
  rw [pairing hs,Finset.sum_div]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_div]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [mul_assoc,← sq]
  change w i j * (d i * (u (x i) / Real.sqrt (Fintype.card I)) -
    d j * (u (x j) / Real.sqrt (Fintype.card I))) ^ 2 = _
  rw [← mul_div_assoc,← mul_div_assoc,← sub_div,div_pow,
    Real.sq_sqrt (by positivity),← mul_div_assoc]

omit [Fintype I] in
theorem weight_symm [MetricSpace X] (η : ℝ → ℝ) (p : ℕ) (r : ℝ) (x : I → X) (i j : I) :
    weight η p r x i j = weight η p r x j i := by
  rw [weight,weight,dist_comm]

omit [Fintype I] in
theorem weight_pos [MetricSpace X] {η : ℝ → ℝ} (h : Profile η) (p : ℕ) {r : ℝ} (hr : 0 < r)
    (x : I → X) (i j : I) : 0 ≤ weight η p r x i j :=
  div_nonneg (h.nonneg _) (by positivity)

theorem dimension (I : Type*) [Fintype I] :
    finrank ℝ (EuclideanSpace ℝ I) = Fintype.card I := by simp

#print axioms coords_pairing
#print axioms weight_symm
#print axioms weight_pos
#print axioms dimension
end NonLocalLib.Kernel.RadialGraph
