module

public import NonLocalLib.Application.S12InterpolationCorrectionRows
public import NonLocalLib.Application.S12InterpolationBlocks
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# S12 · Projection error under a fourth derivative bound alone

The exact rows are integrable by the local estimates.
Bounds for the projected rows follow from the errors.
The differentiability hypotheses concern the input only.
The two RK projections act on different fields.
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

theorem pair_pure (d : Jet u B) (m : Mesh h Hmax) (q : SymmetricBonds ν δ)
    (a : Angular ν) (hb : 0 ≤ B) (i j : ι) (x : ι → ℝ) :
    |pairOp ν i j (RK h u) x - pairOp ν i j u x| ≤ dim ι^3/2*(C0 ι*B*Hmax^2) := by
  have hd := dim_nonneg ι
  have hc := C0_nonneg ι
  have e := error_second m (Interpolation.smooth d.smooth) hb d.fourth
  have ce := (RK_measurable h u).sub d.smooth.continuous.measurable
  have p := e.pair_bound (by positivity) i j x
  have g : Integrable (pairRow i j (RK h u-u) x) ν := by
    apply q.toMoment.integrable _ p (by positivity)
    generalize RK h u-u = v at ce ⊢
    change (ι → ℝ) → ℝ at v
    unfold pairRow lengthSq
    fun_prop
  have b := (pair_local q a d hb i j x).1
  have k : pairRow i j (RK h u) x = pairRow i j (RK h u-u) x + pairRow i j u x := by
    funext s
    simp only [pairRow,Pi.sub_apply,Pi.add_apply]
    ring
  unfold pairOp
  simp only [k,Pi.add_apply]
  rw [integral_add g b,add_sub_cancel_right]
  exact (q.toMoment.estimate g p (by positivity)).trans_eq (by ring)

theorem projected_bonds (m : Mesh h Hmax) (q : SymmetricBonds ν δ) (a : Angular ν)
    (d : ∀ j, Jet (U j) B) (hb : 0 ≤ B) (i : ι) (x : ι → ℝ) :
    |bonds ν (project h U) i x - bonds ν U i x| ≤ dim ι^4/2*(C0 ι*B*Hmax^2) := by
  rw [bonds,bonds,← Finset.sum_sub_distrib]
  exact (sum_abs _ (fun j => pair_pure (d j) m q a hb i j x)).trans_eq (by ring)

theorem divergence_correction (m : Mesh h Hmax) (q : SymmetricBonds ν δ)
    (d : ∀ j, Jet (U j) B) (hb : 0 ≤ B) :
    Lip (RK h (divergence ν (project h U)) - divergence ν U)
      (dim ι*(5*dim ι^3*(C0 ι*B*Hmax^2))) := by
  have e : RK h (divergence ν (project h U)) - divergence ν U =
      fun y => ∑ j, dilationError ν h j (U j) y := by
    unfold divergence project dilationError
    simp only [← tensor_RK m.pos]
    rw [tensor_sum h (axes ι) Finset.univ
      (fun j => gradOp ν j (tensor h (axes ι) (U j)))]
    funext y
    simp only [Pi.sub_apply,Finset.sum_sub_distrib]
  rw [e]
  exact sum_lip (W := fun j => dilationError ν h j (U j))
    (fun j => projected_lip_at m q (d j) hb j)

theorem projected_composite (m : Mesh h Hmax) (q : SymmetricBonds ν δ)
    (d : ∀ j, Jet (U j) B) (hb : 0 ≤ B) (i : ι) (x : ι → ℝ) :
    |gradOp ν i (RK h (divergence ν (project h U))) x - gradOp ν i (divergence ν U) x| ≤
      5*dim ι^5*(C0 ι*B*Hmax^2) := by
  have hd := dim_nonneg ι
  have hc := C0_nonneg ι
  exact (grad_stability q.toMoment (divergence_correction m q d hb) (by positivity)
    i x (divergence_local q d hb i x).1).2.trans_eq (by ring)

theorem jet_consistency (m : Mesh h Hmax) (q : SymmetricBonds ν δ) (a : Angular ν)
    (d : ∀ j, Jet (U j) B) (hb : 0 ≤ B) (α β : ℝ) (i : ι) (x : ι → ℝ) :
    |projectedOp ν h α β U i x - exactOp ν α β U i x| ≤
      coeff ι α β * B * Hmax^2 := by
  rw [projectedOp,exactOp,add_sub_add_comm,← mul_sub,← mul_sub]
  apply (abs_add_le _ _).trans
  rw [abs_mul,abs_mul]
  exact (add_le_add
    (mul_le_mul_of_nonneg_left (projected_bonds m q a d hb i x) (abs_nonneg α))
    (mul_le_mul_of_nonneg_left (projected_composite m q d hb i x) (abs_nonneg β))).trans_eq
      (by unfold coeff;ring)

#print axioms jet_consistency

end NonLocalLib.Application.S12.Interpolation
