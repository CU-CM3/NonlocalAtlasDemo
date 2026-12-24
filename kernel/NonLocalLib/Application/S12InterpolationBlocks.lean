module

public import NonLocalLib.Application.S12InterpolationPairLocal
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# S12 · Local limits of the two blocks of (8)

The composition keeps its full inner divergence prior to
integration. Each gradient component is integrable against
the outer bond measure. The limiting differential terms
are combined before estimating the total error.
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

variable {δ : ℝ} {U : Displacement ι}

def gradDiv (U : Displacement ι) (i : ι) (x : ι → ℝ) :=
  ∑ j, PD i (PD j (U j)) x

def limitingBonds (U : Displacement ι) (i : ι) (x : ι → ℝ) :=
  (lap (U i) x + 2 * gradDiv U i x)/(2*(dim ι+2))

theorem bonds_local (q : SymmetricBonds ν δ) (a : Angular ν)
    (d : ∀ j, Jet (U j) B) (hb : 0 ≤ B) (i : ι) (x : ι → ℝ) :
    |bonds ν U i x - limitingBonds U i x| ≤ dim ι^6*B*δ^2 := by
  have e : (∑ j, localPair i j (U j) x) = limitingBonds U i x := by
    unfold localPair limitingBonds gradDiv
    simp [← Finset.sum_div,Finset.sum_add_distrib,unitEntry,ite_mul,Finset.mul_sum]
  rw [← e,bonds,← Finset.sum_sub_distrib]
  exact (sum_abs _ (fun j => (pair_local q a (d j) hb i j x).2)).trans_eq (by ring)

theorem divergence_local (q : SymmetricBonds ν δ) (d : ∀ j, Jet (U j) B)
    (hb : 0 ≤ B) (i : ι) (x : ι → ℝ) :
    Integrable (gradRow i (divergence ν U) x) ν ∧
    |gradOp ν i (divergence ν U) x - gradDiv U i x| ≤
      (dim ι^7 + dim ι^5)*B*δ^2 := by
  let f (j : ι) := gradRow i (gradOp ν j (U j)) x
  have b (j : ι) (_ : j ∈ Finset.univ) : Integrable (f j) ν :=
    (grad_grad_local q (d j) hb i j x).1
  have e : gradRow i (divergence ν U) x = fun s => ∑ j, f j s := by
    funext s
    simp only [gradRow,inc,divergence,← Finset.sum_sub_distrib,Finset.mul_sum,f]
  unfold gradOp gradDiv
  rw [e,integral_finsetSum _ b,← Finset.sum_sub_distrib]
  exact ⟨integrable_finsetSum _ b,
    (sum_abs _ (fun j => (grad_grad_local q (d j) hb i j x).2)).trans_eq (by ring)⟩

#print axioms divergence_local

end NonLocalLib.Application.S12.Interpolation
