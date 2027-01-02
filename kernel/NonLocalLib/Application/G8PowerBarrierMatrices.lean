module

public import NonLocalLib.Application.G8DebiasStatement
public import NonLocalLib.Application.G8PowerBarrierExpansion
public import NonLocalLib.Application.G8PowerBarrierGeometry
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# G8 · Taylor coefficients in an orthonormal basis
-/

@[expose] public section
noncomputable section

namespace NonLocalLib.Application.G8.PowerBarrier

open MeasureTheory Filter Topology Metric Set
open scoped ENNReal NNReal RealInnerProductSpace Classical

open NonLocalLib.Application.G7Moments NonLocalLib.Application.G7Taylor
open NonLocalLib.Application.G7Radial

variable {d : ℕ} {o x y : Vec d} {r h β α p s : ℝ}

def slope (a : Vec d) (r β : ℝ) (i : Fin d) := β*a i/r

def shape (a : Vec d) (r β : ℝ) (i j : Fin d) :=
  ((if i=j then β else 0) + β*(β-2)*a i*a j)/r^2

theorem lin (a z : Vec d) (r β : ℝ) : linear (slope a r β) z = β*⟪a,z⟫/r := by
  rw [linear,real_inner_comm,EuclideanSpace.inner_eq_star_dotProduct,dotProduct,Finset.mul_sum,
    Finset.sum_div]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp [slope]
  ring

theorem qq (a z : Vec d) (r β : ℝ) :
    G7Tests.quad (shape a r β) z = curve β ⟪a,z⟫ (‖z‖^2)/r^2 := by
  have he : ⟪a,z⟫ = ∑ i, a i*z i := by
    rw [real_inner_comm,EuclideanSpace.inner_eq_star_dotProduct,dotProduct]
    simp
  have hh : ‖z‖^2 = ∑ i, z i * z i := by
    simp only [EuclideanSpace.norm_sq_eq,Real.norm_eq_abs,sq_abs,← sq]
  rw [G7Tests.quad,curve,he,hh,sq,Finset.sum_mul_sum]
  simp only [shape,div_mul_eq_mul_div,← Finset.sum_div,add_mul,Finset.sum_add_distrib,
    ite_mul,zero_mul,Finset.sum_ite_eq,Finset.mem_univ,ite_true,Finset.mul_sum]
  congr 2
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

theorem sqsum {a : Vec d} (ha : ‖a‖ = 1) : ∑ i, a i * a i = 1 := by
  have h := EuclideanSpace.norm_sq_eq a
  rw [ha] at h
  simpa [Real.norm_eq_abs,sq_abs,← sq] using h.symm

theorem diag {a : Vec d} (ha : ‖a‖ = 1) (r β : ℝ) :
    (∑ i, shape a r β i i) = β*(d+β-2)/r^2 := by
  simp only [shape,ite_true,← Finset.sum_div,Finset.sum_add_distrib,Finset.sum_const,
    Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,mul_assoc,← Finset.mul_sum,sqsum ha]
  ring

theorem pair {a : Vec d} (ha : ‖a‖ = 1) (r β α : ℝ) :
    (∑ i, slope a r (-α) i*slope a r β i) = -(α*β)/r^2 := by
  have he (i : Fin d) : slope a r (-α) i*slope a r β i = -(α*β)/r^2*(a i*a i) := by
    unfold slope
    ring
  simp_rw [he]
  rw [← Finset.mul_sum,sqsum ha,mul_one]

end NonLocalLib.Application.G8.PowerBarrier
