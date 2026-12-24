module

public import NonLocalLib.Application.S12InterpolationReflections
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# S12 · Completing the fourth-order tensor from (22)

The prescribed entries have paired indices. Reflections
give zero for the rest. Taking a trace then recovers the
identity covariance needed by the gradient and divergence.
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

def Diagonal (ν : Measure (ι → ℝ)) : Prop :=
  ∀ i j, fourth ν i i j j = (1 + 2*unitEntry i j)/(dim ι+2)

theorem Angular.diagonal (a : Angular ν) : Diagonal ν := by
  intro i j
  rw [a i i j j]
  by_cases e : i = j <;> simp [unitEntry,e]
  ring

theorem angular_of_diagonal (a : Invariant ν) (e : Diagonal ν) : Angular ν := by
  intro i j k l
  by_cases ij : i = j
  · subst j
    by_cases kl : k = l
    · subst l
      rw [e i k]
      by_cases h : i = k <;> simp [unitEntry,h]
      ring
    rw [fourth_singleton a i kl]
    by_cases h : i = k
    · subst i; simp [unitEntry,kl]
    simp [unitEntry,kl,h]
  by_cases ik : i = k
  · subst k
    rw [fourth_cross]
    by_cases jl : j = l
    · subst l
      rw [e i j]
      simp [unitEntry,ij]
    rw [fourth_singleton a i jl]
    simp [unitEntry,ij,jl,Ne.symm ij]
  by_cases il : i = l
  · subst l
    rw [fourth_end]
    by_cases kj : k = j
    · subst k
      rw [e i j]
      simp [unitEntry,ij]
    rw [fourth_singleton a i kj]
    simp [unitEntry,ij,ik,Ne.symm kj]
  rw [fourth_odd a (Ne.symm ij) (Ne.symm ik) (Ne.symm il)]
  simp [unitEntry,ij,ik,il]

omit [DecidableEq ι] in
theorem trace_row (s : ι → ℝ) (i j : ι) :
    (∑ k, (s i*s j / lengthSq s)*(s k*s k)) = s i*s j := by
  rw [← Finset.mul_sum]
  simp_rw [← sq]
  change s i*s j / lengthSq s * lengthSq s = s i*s j
  by_cases h : lengthSq s = 0
  · have hs : ‖s‖ = 0 := by
      have g := length_dom s
      rw [h] at g
      nlinarith
    simp [norm_eq_zero.mp hs]
  exact div_mul_cancel₀ _ h

theorem angular_covariance (m : Moment ν) (a : Angular ν) (i j : ι) :
    (∫ s, s i*s j ∂ν) = unitEntry i j := by
  have f (k : ι) (_ : k ∈ Finset.univ) := m.fourth_int i j k k
  have r : (∫ s, s i*s j ∂ν) = ∑ k, fourth ν i j k k := by
    rw [show (fun s : ι → ℝ => s i*s j) = _ from funext (fun s => (trace_row s i j).symm)]
    exact integral_finsetSum _ f
  rw [r]
  unfold Angular at a
  simp only [a,← Finset.sum_div,Finset.sum_add_distrib]
  have hd := dim_nonneg ι
  by_cases e : i = j
  · subst j
    simp [unitEntry,dim]
    field_simp
    ring
  simp [unitEntry,e]

#print axioms angular_of_diagonal
#print axioms angular_covariance

end NonLocalLib.Application.S12.Interpolation
