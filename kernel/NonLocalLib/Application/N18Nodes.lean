module

public import NonLocalLib.Application.N18
public import NonLocalLib.Application.N18Bounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Quadrature nodes for the split formula. The exponential rule uses the
parameter of equation (37). Since equation (13) squares the supplied
parameter, the resolvent argument here is exp(y), not exp(2y). -/

@[expose] public section
noncomputable section
open Real Set NonLocalLib.Kernel.Resolvent
namespace NonLocalLib.Application.N18Bounds.Quadrature

structure Nodes (J : Type*) where
  t : J → ℝ
  u : J → ℝ
  a : J → ℝ
  b : J → ℝ
  positive : ∀ j, 0 < t j ∧ 0 < u j

variable {J E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

def rectangle {N : ℕ} (β : ℝ) (x y : Fin N → ℝ)
    (h : ∀ j, 0 < x j ∧ 0 < y j) : Nodes (Fin N) :=
  ⟨x,y,(fun _ => 1/(2*N*β)),(fun _ => 1/(2*N*(1-β))),h⟩

abbrev Gaussian (M N r : ℕ) := Nodes (Fin M × Fin N × Fin r)

def k (N : ℕ) := 1 / √(N:ℝ)
def y (N : ℕ) (j : Fin (2*N+1)) := ((j.val:ℝ)-N)*k N
def exponential (N : ℕ) (β : ℝ) : Nodes (Fin (2*N+1)) where
  t j := exp (y N j)
  u _ := 1
  a j := k N * exp (2*β*y N j)
  b _ := 0
  positive _ := ⟨exp_pos _,zero_lt_one⟩

namespace Nodes
variable [Fintype J]

def scalarRule (q : Nodes J) (lam : ℝ) :=
  ∑ j, (q.a j / (1 + (q.t j)^2 * lam) + q.b j / (lam + (q.u j)^2))

def operator (q : Nodes J) (β : ℝ) (R S : ℝ → E →L[ℝ] E) :=
  (constant β)⁻¹ • ∑ j, (q.a j • R (q.t j) + q.b j • S (q.u j))

lemma action (q : Nodes J) (β μ : ℝ) (R S : ℝ → E →L[ℝ] E) (v : E) (hm : 0 < μ)
    (r : ∀ t, 0 < t → R t v = scalar μ t • v)
    (s : ∀ t, 0 < t → S t v = (μ / (1 + t ^ 2 * μ)) • v) :
    q.operator β R S v = ((constant β)⁻¹ * q.scalarRule μ⁻¹) • v := by
  let ev : (E →L[ℝ] E) →ₗ[ℝ] E :=
    { toFun := fun M => M v
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  change ev (q.operator β R S) = _
  rw [operator,map_smul,map_sum,
    mul_smul,scalarRule,Finset.sum_smul]
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  rw [map_add,map_smul,map_smul]
  change q.a j • R (q.t j) v + q.b j • S (q.u j) v = _
  rw [r _ (q.positive j).1,s _ (q.positive j).2,
    smul_smul,smul_smul,← add_smul,scalar]
  congr 1
  have a : 0 < μ + (q.t j)^2 := by positivity
  have b : 0 < 1 + (q.u j)^2 * μ := by positivity
  have c : 0 < 1 + (q.t j)^2 * μ⁻¹ := by positivity
  have d : 0 < μ⁻¹ + (q.u j)^2 := by positivity
  field_simp

end Nodes

lemma matching (N : ℕ) (β lam : ℝ) :
    (exponential N β).scalarRule lam =
      ∑ j : Fin (2*N+1), k N * exp (2*β*y N j) / (1+exp (2*y N j)*lam) := by
  unfold Nodes.scalarRule
  apply Finset.sum_congr rfl
  intro j _
  simp only [exponential,zero_div,add_zero]
  rw [two_mul (y N j),Real.exp_add,← sq]

/-- At a node with exp(y) = 2 the two arguments have distinct
responses even for the scalar eigenvalue one. -/
lemma argument_check : scalar 1 (exp (Real.log 2)) ≠ scalar 1 (exp (2*Real.log 2)) := by
  rw [two_mul,Real.exp_add,← sq,Real.exp_log (by norm_num)]
  norm_num [scalar]

end NonLocalLib.Application.N18Bounds.Quadrature
