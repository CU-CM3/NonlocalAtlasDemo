module

public import NonLocalLib.Application.C9EscapeNegative
public import NonLocalLib.Application.C10Translation
public import NonLocalLib.Application.C9DirectCoordinates
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# C9 · Bessel semigroup law on the scalar Lp chart
-/

@[expose] public section
noncomputable section

namespace NonLocalLib.Application.C9.Direct

open MeasureTheory Filter Topology Metric Set
open scoped ENNReal NNReal RealInnerProductSpace Classical

open NonLocalLib.Kernel NonLocalLib.Kernel.Translation NonLocalLib.Kernel.Fractional
open NonLocalLib.Application.C10 (grad normalization)
open NonLocalLib.Application.C10.Inversion hiding riesz
open NonLocalLib.Application.C10.Average
open scoped ContDiff
open Dirichlet Rotation Scale

variable {n : ℕ} {s p q : ℝ}
local notation "X" => Space n
variable {f : Space n → ℝ} {Ω : Set (Space n)}

variable [Fact (1 ≤ ENNReal.ofReal p)]


variable {t : ℝ}

theorem order_L2 (hs : 0 < s) (ht : 0 < t) (h : t < s) (u : Dirichlet.Field n) :
    J n t (J n (s-t) u) = J n s u := by
  apply trans_inj
  apply Lp.ext
  filter_upwards [(bessel_symbol ht.le).apply (J n (s-t) u),
    (bessel_symbol (sub_nonneg.mpr h.le)).apply u,(bessel_symbol hs.le).apply u]
    with ξ ha hb hc
  change trans n (act (bessel t) (act (bessel (s-t)) u)) ξ = trans n (act (bessel s) u) ξ
  change trans n (act (bessel t) (act (bessel (s-t)) u)) ξ = _ at ha
  rw [ha,J,hb,hc,← mul_assoc]
  have h₁ : 0 < 1+freqSq ξ := by unfold freqSq; positivity
  rw [bessel,bessel,bessel,← Complex.ofReal_mul,mask,mask,← Real.rpow_add h₁,
    show -(t/2) + -((s-t)/2) = -(s/2) by ring]
  rfl

theorem order_Lp (hs : 0 < s) (ht : 0 < t) (h : t < s) (hp : 1 < p) (u : LpR n p) :
    smoothOp n p ht (smoothOp n p (sub_pos.mpr h) u) = smoothOp n p hs u := by
  refine (inclusion_dense n p).induction_on
    (p:=fun w => smoothOp n p ht (smoothOp n p (sub_pos.mpr h) w) = smoothOp n p hs w)
    u (isClosed_eq (by fun_prop) (by fun_prop)) ?_
  intro V
  have hv : InP p V.val := V.property
  change smoothOp _ _ _ (smoothOp _ _ _ (packP V.val hv)) = smoothOp _ _ _ (packP V.val hv)
  rw [smooth_pack (sub_pos.mpr h) hp.le hv,smooth_pack ht hp.le,smooth_pack hs hp.le hv]
  apply Lp.ext
  exact (pack_ae _ _).trans ((EventuallyEq.of_eq (congrArg (fun w : Dirichlet.Field n => (w : X → ℝ))
    (order_L2 hs ht h V.val))).trans (pack_ae _ _).symm)

end NonLocalLib.Application.C9.Direct
