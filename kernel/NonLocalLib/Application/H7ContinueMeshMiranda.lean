module

public import NonLocalLib.Application.H7ContinueMeshGreen
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# H7 · The Hessian and Laplacian norms agree on smooth Dirichlet tests
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.H7Continue
open Real Set MeasureTheory Filter Topology
open scoped RealInnerProductSpace

variable {d : ℕ} {κ h C t r : ℝ}

variable {R : Polytope d}

def Jet.laplace (f : Jet d) (x : Plane d) := ∑ i, f.second x i i

theorem Jet.laplace_cont (f : Jet d) : Continuous f.laplace :=
  continuous_finsetSum _ (fun i _ => f.second_cont i i)

theorem tensor_integral {B : Set (Plane d)} (hc : IsCompact B)
    {g : Plane d → Fin d → Fin d → ℝ} (hg : ∀ i j, Continuous (fun x => g x i j)) :
    (∫ x in B, ∑ i, ∑ j, g x i j) =
      ∑ i, ∑ j, ∫ x in B, g x i j := by
  have hi (i j) : IntegrableOn (fun x => g x i j) B :=
    (hg i j).continuousOn.integrableOn_compact hc
  rw [integral_finsetSum _ (fun i _ => integrable_finsetSum _ (fun j _ => hi i j))]
  exact Finset.sum_congr rfl (fun i _ => integral_finsetSum _ (fun j _ => hi i j))

theorem DirichletTest.miranda (f : DirichletTest R) :
    (∫ x in R.body, hsSquare (f.second x)) = ∫ x in R.body, (f.laplace x)^2 := by
  have he : (fun x => (f.laplace x)^2) =
      fun x => ∑ i, ∑ j, f.second x i i * f.second x j j := by
    funext x
    rw [Jet.laplace,sq,Finset.sum_mul]
    simp_rw [Finset.mul_sum]
  have hj := tensor_integral (g := fun x i j => f.second x i i * f.second x j j)
    R.compact (fun i j => (f.second_cont i i).mul (f.second_cont j j))
  have hi := tensor_integral (g := fun x i j => (f.second x i j)^2)
    R.compact (fun i j => (f.second_cont i j).pow 2)
  rw [he,hj,show (∫ x in R.body, hsSquare (f.second x)) = _ from hi]
  symm
  rw [← sub_eq_zero,← Finset.sum_sub_distrib]
  simp_rw [← Finset.sum_sub_distrib,f.balance]
  let a := fun i j => ∫ x, f.flux i j x ∂R.surface
  have hh : (∑ i, ∑ j, a i j) = -(∑ i, ∑ j, a i j) := by
    conv_lhs => rw [Finset.sum_comm]
    simp only [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => f.flux_sum i j
  change (∑ i, ∑ j, a i j) = 0
  linarith

#print axioms DirichletTest.miranda

end NonLocalLib.Application.H7Continue
