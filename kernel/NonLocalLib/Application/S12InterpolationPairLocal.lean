module

public import NonLocalLib.Application.S12InterpolationHessian
public import NonLocalLib.Application.S12InterpolationCompositeLocal
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# S12 · Local limit of an individual bond interaction

We integrate the directional quadratic polynomial against
the normalized pair weight, reduce the resulting tensor
using isotropic fourth moments and estimate the remaining
fourth-order difference with the second moment alone.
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

variable {δ : ℝ}

theorem quadratic_moment (m : Moment ν) (u : ScalarMap ι) (i j : ι) (x : ι → ℝ) :
    Integrable (fun s => (s i*s j / lengthSq s)*(D2 s u x/2)) ν ∧
    (∫ s, (s i*s j / lengthSq s)*(D2 s u x/2) ∂ν) =
      (∑ k, ∑ l, fourth ν i j k l*PD l (PD k u) x)/2 := by
  let f (k l : ι) (s : ι → ℝ) := (s i*s j / lengthSq s)*(s k*s l)*PD l (PD k u) x
  have b (k l : ι) (_ : l ∈ Finset.univ) : Integrable (f k l) ν :=
    (m.fourth_int i j k l).mul_const _
  have b' (k : ι) (_ : k ∈ Finset.univ) :
      Integrable (fun s => ∑ l, f k l s) ν := integrable_finsetSum _ (b k)
  have eq : (fun s => (s i*s j / lengthSq s)*(D2 s u x/2)) =
      fun s => (∑ k, ∑ l, f k l s)/2 := by
    funext s
    simp only [D2,D1,f,← mul_div_assoc,Finset.mul_sum,mul_assoc]
  rw [eq]
  refine ⟨(integrable_finsetSum _ b').div_const _,?_⟩
  rw [integral_div,integral_finsetSum _ b']
  congr 1
  apply Finset.sum_congr rfl
  intro k _
  rw [integral_finsetSum _ (b k)]
  simp only [f,integral_mul_const,fourth]

theorem pair_local (m : SymmetricBonds ν δ) (a : Angular ν) (d : Jet u B)
    (hb : 0 ≤ B) (i j : ι) (x : ι → ℝ) :
    Integrable (pairRow i j u x) ν ∧
    |pairOp ν i j u x - localPair i j u x| ≤ dim ι^5*B*δ^2 := by
  have hd := dim_nonneg ι
  obtain ⟨li,le⟩ := quadratic_moment m.toMoment u i j x
  have e (s : ι → ℝ) :
      |pairRow i j u x s - (s i*s j / lengthSq s)*(D2 s u x/2)| ≤
        dim ι^4*B*‖s‖^4 := by
    rw [pairRow,← mul_sub,abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) (bond_factor s i j)).trans
      ((centered_second d.smooth d.fourth hb x s).trans_eq (by ring))
  have qi : Integrable (pairRow i j u x) ν := by
    apply m.fourth_recovery _ li (by positivity : 0 ≤ dim ι^4*B) e
    have a := d.smooth.continuous
    change (ι → ℝ) → ℝ at u
    unfold pairRow lengthSq
    fun_prop
  refine ⟨qi,?_⟩
  rw [← contraction a d.smooth,← le,show dim ι^5*B*δ^2 = dim ι*(dim ι^4*B)*δ^2 by ring]
  exact m.remainder qi li (by positivity) e

#print axioms pair_local

end NonLocalLib.Application.S12.Interpolation
