module

public import NonLocalLib.Application.S12InterpolationSymmetry
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.FDeriv.CompCLM
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# S12 · Symmetry of the Hessian and its isotropic contraction

With the prescribed fourth angular moment the normalized
bond tensor recovers the scalar Laplacian and twice the
mixed Hessian. The mixed partials commute by C⁴ regularity.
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

theorem second_direction (c : ContDiff ℝ 4 u) (i j : ι) (x : ι → ℝ) :
    PD j (PD i u) x = fderiv ℝ (fderiv ℝ u) x (Pi.single j 1) (Pi.single i 1) := by
  have d := (regular_step (r := 3) c (by norm_num) (by norm_num) i).2
  rw [(directional (d.differentiable (by norm_num)) j).pd,
      (directional (c.differentiable (by norm_num)) i).pd]
  have e := ((c.fderiv_right (m := 3) (by norm_num)).differentiable (by norm_num) x).hasFDerivAt
  have b := e.clm_apply (hasFDerivAt_const (𝕜 := ℝ) (Pi.single i (1:ℝ)) x)
  simp [b.fderiv]

theorem commute (c : ContDiff ℝ 4 u) (i j : ι) (x : ι → ℝ) :
    PD j (PD i u) x = PD i (PD j u) x := by
  rw [second_direction c,second_direction c]
  exact c.contDiffAt.isSymmSndFDerivAt (by norm_num) _ _

def lap (u : ScalarMap ι) (x : ι → ℝ) := ∑ k, PD k (PD k u) x

def localPair (i j : ι) (u : ScalarMap ι) (x : ι → ℝ) :=
  (unitEntry i j*lap u x + 2*PD i (PD j u) x)/(2*(dim ι+2))

theorem contraction (a : Angular ν) (c : ContDiff ℝ 4 u) (i j : ι) (x : ι → ℝ) :
    (∑ k, ∑ l, fourth ν i j k l*PD l (PD k u) x)/2 = localPair i j u x := by
  unfold Angular at a
  simp only [a,div_mul_eq_mul_div,← Finset.sum_div,add_mul,Finset.sum_add_distrib,
    mul_assoc]
  have hd := dim_nonneg ι
  simp [localPair,lap,unitEntry,ite_mul,commute c i j]
  split <;> field_simp <;> ring

#print axioms contraction

end NonLocalLib.Application.S12.Interpolation
