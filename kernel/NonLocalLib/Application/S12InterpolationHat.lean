module

public import NonLocalLib.Application.S12InterpolationSolutions
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# S12 · The hat function behind the cubic collocation basis

These interval identities compute the overlap of two
piecewise linear hats. All changes of polynomial piece
are justified on closed intervals, including all knots.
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

def hat (t : ℝ) := max (1-|t|) 0

def overlap (d t : ℝ) := hat t * hat (t-d)

theorem hat_cont : Continuous hat := by unfold hat;fun_prop

theorem hat_zero {t : ℝ} (h : 1 ≤ |t|) : hat t = 0 :=
  max_eq_right (sub_nonpos.mpr h)

theorem hat_left {t : ℝ} (a : -1 ≤ t) (b : t ≤ 0) : hat t = 1+t := by
  unfold hat
  rw [abs_of_nonpos b,max_eq_left (by linarith)]
  ring

theorem hat_right {t : ℝ} (a : 0 ≤ t) (b : t ≤ 1) : hat t = 1-t := by
  unfold hat
  rw [abs_of_nonneg a,max_eq_left (by linarith)]

theorem overlap_cont (d : ℝ) : Continuous (overlap d) :=
  hat_cont.mul (hat_cont.comp (continuous_id.sub continuous_const))

theorem overlap_interval (d a b : ℝ) : IntervalIntegrable (overlap d) volume a b :=
  (overlap_cont d).intervalIntegrable _ _

theorem overlap_window {d : ℝ} (h : d ≤ 2) :
    (∫ t, overlap d t) = ∫ t in (d-1)..1, overlap d t := by
  rw [intervalIntegral.integral_of_le (by linarith)]
  symm
  apply setIntegral_eq_integral_of_forall_compl_eq_zero
  intro t ht
  unfold overlap
  by_cases e : d-1 < t
  · have a : 1 < t := lt_of_not_ge fun p => ht ⟨e,p⟩
    rw [hat_zero (a.le.trans (le_abs_self _)),zero_mul]
  have a : 1 ≤ |t-d| := le_trans (by linarith) (neg_le_abs _)
  rw [hat_zero a,mul_zero]

def antiderivative (p q r t : ℝ) := p/3*t^3 + q/2*t^2 + r*t

theorem quadratic_integral {a b : ℝ} (d p q r : ℝ) (ab : a ≤ b)
    (valid : ∀ t, a ≤ t → t ≤ b → overlap d t = p*t^2+q*t+r) :
    (∫ t in a..b, overlap d t) =
      antiderivative p q r b - antiderivative p q r a := by
  apply intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ab
    (by unfold antiderivative;fun_prop) _ (overlap_interval d _ _)
  intro t ht
  rw [valid t ht.1.le ht.2.le]
  have D := hasDerivAt_id' t
  convert ((((D.pow 3).const_mul (p/3)).add ((D.pow 2).const_mul (q/2))).add
    (D.const_mul r)) using 1
  · rfl
  · norm_num
    ring

#print axioms quadratic_integral

end NonLocalLib.Application.S12.Interpolation
