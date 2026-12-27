module

public import NonLocalLib.Application.C9ScaleDual
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Uniqueness of the vector field in the completed graph
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.C9.Scale
open MeasureTheory Filter Topology Set Metric
open Real
open scoped ENNReal NNReal Classical BigOperators

open scoped FourierTransform RealInnerProductSpace ComplexConjugate SchwartzMap
open NonLocalLib.Kernel

variable {n : ℕ} {s a b c C t r : ℝ}
local notation "X" => Space n

open Dirichlet Rotation
open C10.Inversion hiding riesz
open scoped ContDiff

variable {u f v : Space n → ℝ} {z w : Space n → ℂ} {p q : ℝ≥0∞}

open C10.Average

variable {U V W : Field n} {T : Field n →L[ℝ] Field n}

variable [Fact (1 ≤ ENNReal.ofReal r)]

variable [NeZero n]


theorem XS.weak (hs : 0 < s) (hl : s < 1) (hr : 1 < r) {z : Graph n r} (hz : XS s z)
    (hd : ContDiff ℝ ∞ v) (hc : HasCompactSupport v) (i : Fin n) :
    (∫ x, readV i z.snd x * v x) = -(∫ x, z.fst x * partialRiesz s v i x) := by
  have h := conj_ex hr
  have ha := continuous_pair (n:=n) h (v:=v) (hd.continuous.memLp_of_hasCompactSupport hc)
  have hb := continuous_pair h (partial_mem hs hl (exp_gt h.symm) hd hc i)
  let F := fun w : Graph n r => ∫ x, readV i w.snd x * v x
  let G := fun w : Graph n r => -(∫ x, w.fst x * partialRiesz s v i x)
  have hf : Continuous F := ha.comp (show Continuous (fun w : Graph n r => readV i w.snd) by
    fun_prop)
  have hg : Continuous G := (hb.comp (show Continuous (fun w : Graph n r => w.fst) by
    fun_prop)).neg
  refine closure_minimal ?_ (isClosed_eq hf hg) hz
  rintro w ⟨f,hD,hC,hu,hv⟩
  have he := read_grad.mp hv i
  change F w = G w
  unfold F G
  refine Eq.trans ?_ ((skew_test hs hl hD hC hd hc i).trans ?_)
  · apply integral_congr_ae
    filter_upwards [he] with x hx
    rw [hx]
  congr 1
  apply integral_congr_ae
  filter_upwards [hu] with x hx
  rw [hx]

theorem XS.unique (hs : 0 < s) (hl : s < 1) (hr : 1 < r) {z w : Graph n r}
    (hz : XS s z) (hw : XS s w) (he : z.fst = w.fst) : z.snd = w.snd := by
  apply read_ext
  intro i
  apply Lp.ext
  apply ae_eq_of_integral_contDiff_smul_eq
    ((Lp.memLp _).locallyIntegrable (Fact.out : 1 ≤ ENNReal.ofReal r))
    ((Lp.memLp _).locallyIntegrable (Fact.out : 1 ≤ ENNReal.ofReal r))
  intro g hd hc
  have h := hz.weak hs hl hr hd hc i
  rw [he,← hw.weak hs hl hr hd hc i] at h
  simpa only [smul_eq_mul,mul_comm] using h

theorem chart_inj (hs : 0 < s) (hl : s < 1) (hr : 1 < r) :
    Function.Injective (chart n hs hl hr) := by
  intro u v h
  have e := congrArg unpack h
  simp only [chart,unpack_assemble] at e
  exact (retract hs hl hr).injective e

theorem smooth_inj (hs : 0 < s) (hl : s < 1) (hr : 1 < r) :
    Function.Injective (smoothOp n r hs) := by
  intro u v he
  have h := XS.unique hs hl hr (chart_XS hs hl hr u) (chart_XS hs hl hr v) he
  apply chart_inj hs hl hr
  apply WithLp.ofLp_injective
  exact Prod.ext he h

#print axioms XS.unique

end NonLocalLib.Application.C9.Scale
