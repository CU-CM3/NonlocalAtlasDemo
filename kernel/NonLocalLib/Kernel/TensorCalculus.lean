module

public import NonLocalLib.Kernel.Calculus
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring

/-!
# Tensor divergence and identities of first-order edge operators

Use a Euclidean space on the product of row and column indices for
rectangular tensors. Its inner product is the Frobenius pairing. The
same measured edge and transpose infrastructure then handles tensors.
-/

@[expose] public section

open MeasureTheory
open scoped RealInnerProductSpace

noncomputable section

namespace NonLocalLib.Kernel.EdgeKernel

open Interaction

abbrev Vector (n : ℕ) := EuclideanSpace ℝ (Fin n)
abbrev Tensor (m n : ℕ) := EuclideanSpace ℝ (Fin m × Fin n)

variable {m n : ℕ} {X : Type*}

/-- Right contraction of a tensor with a column vector. -/
def contract (a : Vector n) : Tensor m n →ₗ[ℝ] Vector m where
  toFun Q := WithLp.toLp 2 fun i => ∑ j, Q (i,j) * a j
  map_add' P Q := by
    ext i
    simp [add_mul, Finset.sum_add_distrib]
  map_smul' r Q := by
    ext i
    simp [Finset.mul_sum, mul_assoc]

/-- Rank-one tensor with entries vᵢ aⱼ, viewed as a function of v. -/
def outer (a : Vector n) : Vector m →ₗ[ℝ] Tensor m n where
  toFun v := WithLp.toLp 2 fun p => v p.1 * a p.2
  map_add' u v := by
    ext p
    simp [add_mul]
  map_smul' r v := by
    ext p
    simp [mul_assoc]

def tensorTrace (Q : Tensor n n) : ℝ := ∑ i, Q (i,i)

theorem tensorTrace_outer (a v : Vector n) : tensorTrace (outer a v) = ⟪v,a⟫ := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial]
  change (∑ i, v i * a i) = a.ofLp ⬝ᵥ v.ofLp
  rw [dotProduct_comm]
  rfl

theorem contract_outer (a : Vector n) (v : Vector m) :
    contract a (outer a v) = ⟪a,a⟫ • v := by
  ext i
  rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial]
  change (∑ j, v i * a j * a j) = (∑ j, a j * a j) * v i
  rw [Finset.sum_mul]
  exact Finset.sum_congr rfl fun j _ => by ring

theorem contract_transpose (a : Vector n) (v : Vector m) (Q : Tensor m n) :
    ⟪v, contract a Q⟫ = ⟪outer a v,Q⟫ := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, EuclideanSpace.inner_eq_star_dotProduct,
    star_trivial, star_trivial]
  change (∑ i, (∑ j, Q (i,j) * a j) * v i) = ∑ p : Fin m × Fin n, Q p * (v p.1 * a p.2)
  rw [Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.sum_mul]
  exact Finset.sum_congr rfl fun j _ => by ring

def tensorDiv (m : ℕ) (α : X → X → Vector n) (h : ∀ x y, α y x = -α x y) :
    EdgeKernel X (Tensor m n) (Vector m) where
  act x y := contract (α x y)
  adj x y := outer (α x y)
  anti x y Q := by
    rw [h x y]
    ext i
    simp [contract, Finset.sum_neg_distrib]
  transpose x y := contract_transpose (α x y)

theorem dual_trace (α : X → X → Vector n) (h : ∀ x y, α y x = -α x y)
    (u : X → Vector n) (x y : X) :
    (gradient α h).dual u x y = tensorTrace ((tensorDiv n α h).dual u x y) := by
  rw [dual_gradient]
  exact (tensorTrace_outer (α x y) (u x - u y)).symm

variable (α : X → X → Vec3) (h : ∀ x y, α y x = -α x y)

theorem div_curl_edge (u : X → Vec3) (x y : X) :
    (divergence α h).edge ((curl α h).dual u) x y = 0 := by
  rw [edge, (curl α h).dual_symmetric u x y, dual_curl]
  change ⟪α x y, crossLeft (α x y) (u y - u x) + crossLeft (α x y) (u y - u x)⟫ = 0
  rw [inner_add_right, real_inner_comm, inner_crossLeft, add_zero]

theorem curl_div_edge (u : X → ℝ) (x y : X) :
    (curl α h).edge ((divergence α h).dual u) x y = 0 := by
  rw [edge, (divergence α h).dual_symmetric u x y, dual_divergence]
  change crossLeft (α x y) (_ + _) = 0
  rw [map_add, map_smul, crossLeft_self, smul_zero, add_zero]

/-- The three-dimensional decomposition before integrating the second endpoint. -/
theorem tensor_minus_gradient_edge (u : X → Vec3) (x y : X) :
    (tensorDiv 3 α h).edge ((tensorDiv 3 α h).dual u) x y -
      (gradient α h).edge ((gradient α h).dual u) x y =
      (curl α h).edge ((curl α h).dual u) x y := by
  rw [edge, edge, edge, (tensorDiv 3 α h).dual_symmetric u x y,
    (gradient α h).dual_symmetric u x y, (curl α h).dual_symmetric u x y,
    map_add, map_add, map_add, dual_gradient]
  let a := α x y
  let d := u x - u y
  change contract a (outer a d) + contract a (outer a d) -
    (⟪d,a⟫ • a + ⟪d,a⟫ • a) =
    crossLeft a (-crossLeft a d) + crossLeft a (-crossLeft a d)
  rw [contract_outer, map_neg, crossLeft_twice]
  abel

variable [MeasurableSpace X]

theorem div_curl_point (μ : Measure X) (u : X → Vec3) :
    (divergence α h).point μ ((curl α h).dual u) = 0 := by
  funext x
  simp [point, net, div_curl_edge]

theorem curl_div_point (μ : Measure X) (u : X → ℝ) :
    (curl α h).point μ ((divergence α h).dual u) = 0 := by
  funext x
  simp [point, net, curl_div_edge]

theorem tensor_minus_gradient (μ : Measure X) (u : X → Vec3) (x : X)
    (hd : Integrable ((tensorDiv 3 α h).edge ((tensorDiv 3 α h).dual u) x) μ)
    (hg : Integrable ((gradient α h).edge ((gradient α h).dual u) x) μ) :
    (tensorDiv 3 α h).point μ ((tensorDiv 3 α h).dual u) x -
      (gradient α h).point μ ((gradient α h).dual u) x =
      (curl α h).point μ ((curl α h).dual u) x := by
  unfold point net
  rw [← integral_sub hd hg]
  exact integral_congr_ae (ae_of_all _ (tensor_minus_gradient_edge α h u x))

end NonLocalLib.Kernel.EdgeKernel
