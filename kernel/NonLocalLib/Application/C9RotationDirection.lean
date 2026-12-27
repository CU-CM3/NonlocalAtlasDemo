module

public import NonLocalLib.Application.C9RotationAnalytic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Directional sign multipliers on real data
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.C9.Rotation
open MeasureTheory Filter Topology Set Metric
open Real
open scoped ENNReal NNReal Classical BigOperators

open scoped FourierTransform RealInnerProductSpace ComplexConjugate SchwartzMap
open NonLocalLib.Kernel

variable {n : ℕ} {s a b c C t r : ℝ}
local notation "X" => Space n

open Dirichlet
open C10.Inversion hiding riesz
open scoped ContDiff

variable {u f v : Space n → ℝ} {z w : Space n → ℂ} {p q : ℝ≥0∞}

def polarity (r : ℝ) : ℝ := if r < 0 then -1 else if 0 < r then 1 else 0

theorem polarity_meas : Measurable polarity :=
  Measurable.ite measurableSet_Iio measurable_const
    (Measurable.ite measurableSet_Ioi measurable_const measurable_const)

theorem polarity_neg (r : ℝ) : polarity (-r) = -polarity r := by
  unfold polarity
  split_ifs <;> norm_num
  all_goals linarith

theorem polarity_bound (r : ℝ) : |polarity r| ≤ 1 := by
  unfold polarity
  split_ifs <;> norm_num

def signM (d ξ : X) := -Complex.I * (polarity ⟪ξ,d⟫ : ℂ)

def hilbert (d : X) := act (signM d)

theorem sign_symbol (d : X) : Symbol (signM d) where
  nonneg := zero_le_one
  measurable := measurable_const.mul
    (Complex.continuous_ofReal.measurable.comp (polarity_meas.comp
      (continuous_id.inner continuous_const).measurable))
  le ξ := by simpa [signM] using polarity_bound ⟪ξ,d⟫
  symmetry ξ := by simp [signM,inner_neg_left,polarity_neg]

def analyticPart (d : X) (U : Field n) :=
  embed n (hilbert d U) - Complex.I • embed n U

theorem analytic_ae (d : X) (U : Field n) :
    ∀ᵐ x, analyticPart d U x = (hilbert d U x : ℂ) - Complex.I * (U x:ℂ) := by
  filter_upwards [Lp.coeFn_sub (embed n (hilbert d U)) (Complex.I • embed n U),
    Lp.coeFn_smul Complex.I (embed n U),embed_ae U,embed_ae (hilbert d U)]
    with x hx hy hv hh
  rw [analyticPart,hx,Pi.sub_apply,hy,Pi.smul_apply,hh,hv,smul_eq_mul]

def projected (d : X) (U : Field n) (ξ : X) :=
  (signM d ξ - Complex.I) * trans n U ξ

theorem projected_ae (d : X) (U : Field n) :
    (wave n (analyticPart d U) : X → ℂ) =ᵐ[volume] projected d U := by
  have h : wave n (analyticPart d U) = trans n (hilbert d U) - Complex.I • trans n U :=
    (map_sub (wave n) _ _).trans (congrArg _ (map_smul (Lp.fourierTransformₗᵢ X ℂ) _ _))
  rw [h]
  filter_upwards [Lp.coeFn_sub (trans n (hilbert d U)) (Complex.I • trans n U),
    Lp.coeFn_smul Complex.I (trans n U),(sign_symbol d).apply U] with ξ hx hy hz
  rw [hx,Pi.sub_apply,hy,Pi.smul_apply,hilbert,hz,smul_eq_mul,projected,sub_mul]

theorem projected_pos (d : X) (U : Field n) : Positive d (projected d U) := by
  intro ξ hx
  simp [projected,signM,polarity,hx]

theorem projected_int (d : X) {U : Field n} (hi : Integrable (trans n U : X → ℂ)) :
    Integrable (projected d U) := by
  have he := sign_symbol d
  apply (hi.norm.const_mul 2).mono'
    (((he.measurable.sub measurable_const).aestronglyMeasurable).mul hi.1)
  filter_upwards with ξ
  rw [Pi.mul_apply,Pi.sub_apply,norm_mul]
  exact mul_le_mul_of_nonneg_right ((norm_sub_le _ _).trans
    (by linarith [he.le ξ,Complex.norm_I])) (norm_nonneg _)

end NonLocalLib.Application.C9.Rotation
