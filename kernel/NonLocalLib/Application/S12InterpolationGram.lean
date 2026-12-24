module

public import NonLocalLib.Application.S12InterpolationAutocorrelation
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# S12 · Positive quadratic forms from products of cubic splines

A new coordinate contributes the integral of a positive
quadratic form on scalar-multiplied coefficients. This
argument permits repeated sites, in particular translated
copies of the same grid.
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

def quad (P : κ → κ → ℝ) (a : κ → ℝ) := ∑ p, ∑ q, a p * a q * P p q

def GramNonneg (P : κ → κ → ℝ) := ∀ a : κ → ℝ, 0 ≤ quad P a

variable {P : κ → κ → ℝ}

theorem gram_one (κ : Type*) [Fintype κ] : GramNonneg (κ := κ) (fun _ _ => 1) := by
  intro a
  simp only [quad,mul_one,← Finset.mul_sum,← Finset.sum_mul]
  exact mul_self_nonneg _

theorem GramNonneg.hats (p : GramNonneg P) (f : κ → ℝ) :
    GramNonneg (fun j k => P j k * phi (|f j - f k|/2)) := by
  intro a
  let g (j k : κ) (t : ℝ) :=
    a j*a k*P j k*(hat (t-f j)*hat (t-f k))
  have b (j k : κ) (_ : k ∈ Finset.univ) : Integrable (g j k) :=
    (hats_integrable _ _).const_mul _
  have b' (j : κ) (_ : j ∈ Finset.univ) :
      Integrable (fun t => ∑ k, g j k t) := integrable_finsetSum _ (b j)
  have z (t : ℝ) : 0 ≤ ∑ j, ∑ k, g j k t := by
    apply (p (fun j => a j * hat (t-f j))).trans_eq
    unfold quad
    apply Finset.sum_congr rfl
    intro j _
    apply Finset.sum_congr rfl
    intro k _
    unfold g
    ring
  apply (integral_nonneg (μ := volume) z).trans_eq
  rw [integral_finsetSum _ b']
  unfold quad
  apply Finset.sum_congr rfl
  intro j _
  rw [integral_finsetSum _ (b j)]
  apply Finset.sum_congr rfl
  intro k _
  unfold g
  rw [integral_const_mul,autocorrelation]
  ring

def basisKernel (X : κ → ι → ℝ) (j k : κ) :=
  ∏ i, phi (|X j i - X k i|/2)

omit [DecidableEq ι] in
theorem basis_gram (X : κ → ι → ℝ) : GramNonneg (basisKernel X) := by
  suffices a : ∀ s : Finset ι, GramNonneg (κ := κ)
      (fun j k => ∏ i ∈ s, phi (|X j i - X k i|/2)) from a _
  intro s
  induction s using Finset.induction_on with
  | empty => simpa using gram_one κ
  | @insert i s hi ih =>
    simp only [Finset.prod_insert hi]
    simpa only [mul_comm (phi _)] using ih.hats (fun j => X j i)

#print axioms basis_gram

end NonLocalLib.Application.S12.Interpolation
