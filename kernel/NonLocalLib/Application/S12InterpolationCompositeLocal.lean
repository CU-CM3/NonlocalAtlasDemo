module

public import NonLocalLib.Application.S12InterpolationGradientLocal
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# S12 · Consistency of the nonlocal gradient of the divergence

We commute a finite displacement through one bond integral,
then estimate the first-derivative approximation on that
displacement. This supplies the extra outer gradient without
taking analytic derivatives of a singular integral.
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

open scoped ContDiff
variable {δ : ℝ}

structure Jet (u : ScalarMap ι) (B : ℝ) : Prop where
  smooth : ContDiff ℝ 4 u
  fourth : Order4 u B

omit [DecidableEq ι] in
theorem grad_stability (q : Moment ν) (d : Lip (u-v) B) (hb : 0 ≤ B)
    (i : ι) (x : ι → ℝ) (b : Integrable (gradRow i v x) ν) :
    Integrable (gradRow i u x) ν ∧ |gradOp ν i u x-gradOp ν i v x| ≤ B*dim ι := by
  have a := d.grad_int q hb i x
  have k : gradRow i u x = gradRow i (u-v) x + gradRow i v x := by
    funext s
    simp only [gradRow,inc,Pi.sub_apply,Pi.add_apply]
    ring
  refine ⟨?_,?_⟩
  · rw [k]
    exact a.add b
  unfold gradOp
  simp only [k,Pi.add_apply]
  rw [integral_add a b,add_sub_cancel_right]
  exact d.grad_bound q hb i x

theorem grad_increment (m : SymmetricBonds ν δ) (a : ContDiff ℝ 4 u)
    (j : ι) (x s : ι → ℝ) :
    gradOp ν j u (x+s)-gradOp ν j u x = gradOp ν j (inc s u) x := by
  unfold gradOp
  rw [← integral_sub (m.grad_integrable a (by norm_num) j (x+s))
    (m.grad_integrable a (by norm_num) j x)]
  apply integral_congr_ae
  refine ae_of_all _ fun t => ?_
  simp only [gradRow,inc,add_right_comm x s t]
  ring

theorem grad_defect_lip (m : SymmetricBonds ν δ) (d : Jet u B)
    (hb : 0 ≤ B) (j : ι) : Lip (gradOp ν j u - PD j u) (dim ι^5*B*δ^2) := by
  have hd := dim_nonneg ι
  have r := smooth d.smooth
  intro x y
  let s := y-x
  have e : x+s = y := by unfold s; rw [add_comm,sub_add_cancel]
  have c : ContDiff ℝ 3 (inc s u) := by
    have a := d.smooth.of_le (by norm_num : (3:ℕ∞ω) ≤ 4)
    have q : ContDiff ℝ 3 (fun t : ι → ℝ => t+s) := contDiff_id.add contDiff_const
    exact (a.comp q).sub a
  have k := grad_local m c (third_inc r d.fourth hb s)
    (by positivity) j x
  rw [((r.one j).shift s).pd,← grad_increment m d.smooth,
    inc,e] at k
  simp only [Pi.sub_apply]
  rw [sub_sub_sub_comm]
  exact k.trans_eq (by unfold s;ring)

theorem grad_grad_local (m : SymmetricBonds ν δ) (d : Jet u B)
    (hb : 0 ≤ B) (i j : ι) (x : ι → ℝ) :
    Integrable (gradRow i (gradOp ν j u) x) ν ∧
    |gradOp ν i (gradOp ν j u) x - PD i (PD j u) x| ≤
      (dim ι^6+dim ι^4)*B*δ^2 := by
  have hd := dim_nonneg ι
  have c := (regular_step (r := 3) d.smooth (by norm_num) (by norm_num) j).2
  have b := grad_local m c (d.fourth j) hb i x
  obtain ⟨p,a⟩ := grad_stability m.toMoment (grad_defect_lip m d hb j) (by positivity)
    i x (m.grad_integrable c (by norm_num) i x)
  exact ⟨p,(abs_sub_le _ _ _).trans ((add_le_add a b).trans_eq (by ring))⟩

#print axioms grad_grad_local

end NonLocalLib.Application.S12.Interpolation
