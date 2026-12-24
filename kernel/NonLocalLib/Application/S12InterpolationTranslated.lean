module

public import NonLocalLib.Application.S12InterpolationGramLower
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# S12 · Translated spline correlations

For finitely many sites and any scalar coefficients,
their aggregate correlation is positive definite as a
function of the physical translation. Distinct translated
copies may overlap or coincide.
-/

@[expose] public section
noncomputable section

namespace NonLocalLib.Application.S12.Interpolation

open Set Filter Topology Function NonLocalLib.Kernel.CubicSpline
open scoped Classical

variable {ι : Type*} [DecidableEq ι] [Fintype ι]
variable {h x y z s : ι → ℝ} {i j : ι} {u v w : ScalarMap ι}
variable {Hmax B M : ℝ}

open MeasureTheory

variable {ν : Measure (ι → ℝ)}

variable {δ R H₀ K E : ℝ} {Ω : Set (ι → ℝ)}
variable {U V W F : Displacement ι}

variable {κ : Type*} [Fintype κ]

def correlation (h : ι → ℝ) (X : κ → ι → ℤ) (a : κ → ℝ) (s : ι → ℝ) :=
  quad (fun j k => shape h (X k) (lattice h (X j)+s)) a

omit [DecidableEq ι] in
theorem correlation_zero (m : Mesh h Hmax) (X : κ → ι → ℤ) (e : Injective X)
    (a : κ → ℝ) : (1/3:ℝ)^Fintype.card ι * (∑ j, (a j)^2) ≤ correlation h X a 0 := by
  refine (lattice_gram X e a).trans_eq ?_
  unfold correlation
  congr 1
  funext j k
  rw [add_zero]
  apply Finset.prod_congr rfl
  intro i _
  unfold lattice
  rw [← sub_mul,abs_mul,abs_of_pos (m.pos i),mul_div_mul_right _ _ (m.pos i).ne']

omit [DecidableEq ι] in
theorem correlation_neg (h : ι → ℝ) (X : κ → ι → ℤ) (a : κ → ℝ) (s : ι → ℝ) :
    correlation h X a (-s) = correlation h X a s := by
  unfold correlation quad
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro k _
  rw [mul_comm (a k)]
  congr 1
  apply Finset.prod_congr rfl
  intro i _
  simp only [Pi.neg_apply,Pi.add_apply]
  rw [show lattice h (X k) i + -s i - lattice h (X j) i =
      -(lattice h (X j) i + s i - lattice h (X k) i) by ring,abs_neg]

omit [DecidableEq ι] [Fintype ι] in
theorem normalized_translate (m : Mesh h Hmax) (k : ι → ℤ)
    (x y : ι → ℝ) (i : ι) :
    phi (|x i/h i - ((lattice h k i + y i)/h i)|/2) =
      phi (|(x + -y) i - lattice h k i|/(2*h i)) := by
  rw [← sub_div,abs_div,abs_of_pos (m.pos i),div_div,Pi.add_apply,Pi.neg_apply,
    mul_comm (h i)]
  rw [show x i - (lattice h k i + y i) = x i + -y i - lattice h k i by ring]

omit [DecidableEq ι] in
theorem correlation_gram {τ : Type*} [Fintype τ] (m : Mesh h Hmax)
    (X : κ → ι → ℤ) (a : κ → ℝ) (T : τ → ι → ℝ) (b : τ → ℝ) :
    0 ≤ ∑ r, ∑ t, b r*b t*correlation h X a (T r - T t) := by
  let Y (p : τ × κ) (i : ι) := (lattice h (X p.2) i + T p.1 i)/h i
  apply (basis_gram Y (fun p => b p.1*a p.2)).trans_eq
  simp only [quad,Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro r _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro t _
  unfold correlation quad
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k _
  have e : basisKernel Y (r,j) (t,k) =
      shape h (X k) (lattice h (X j)+(T r-T t)) := by
    rw [sub_eq_add_neg,← add_assoc]
    apply Finset.prod_congr rfl
    intro i _
    exact normalized_translate m (X k) (lattice h (X j)+T r) (T t) i
  rw [e]
  ring

#print axioms correlation_gram

end NonLocalLib.Application.S12.Interpolation
