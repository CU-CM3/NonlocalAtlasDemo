module

public import NonLocalLib.Application.N16GainSmall
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# N16 · Cost and energy of the translated test
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.N16.Gain
open MeasureTheory Filter Topology Set Metric
open Real
open scoped ENNReal NNReal Classical BigOperators

open scoped RealInnerProductSpace ComplexConjugate FourierTransform

variable {s σ r a b c t R A B C : ℝ} {j k m N : ℕ}

open scoped SchwartzMap ContDiff

variable {n : ℕ}
local notation "X" => C9.Space n
variable {x y z v ξ ζ : C9.Space n}


variable {U V F G : C9.Space n → ℂ} {Ω : Set (C9.Space n)}

def D (σ : ℝ) (v : X) (N : ℕ) (x : X) := wave (2*σ) N ⟪v,x⟫
def trial (σ : ℝ) (v : X) (N : ℕ) (U : X → ℂ) (x : X) := D σ v N x * U x

theorem paired (z w : ℂ) : pair z (w*z) = w.re*‖z‖^2 := by
  rw [pair,map_mul,← mul_assoc,mul_comm z,mul_assoc,Complex.mul_conj,Complex.normSq_eq_norm_sq]
  rw [Complex.mul_re,Complex.conj_re,Complex.ofReal_re,Complex.ofReal_im,mul_zero,sub_zero]

theorem t_pair (σ : ℝ) (v : X) (N : ℕ) (U : X → ℂ) (x : X) :
    pair (U x) (trial σ v N U x) = (D σ v N x).re * ‖U x‖^2 := paired _ _

theorem wave_re (a : ℝ) (m : ℕ) (t : ℝ) : (wave a m t).re ≤ ‖wave a m t‖ :=
  (le_abs_self _).trans (Complex.abs_re_le_norm _)

theorem wave_meas (a : ℝ) (m : ℕ) : Measurable (wave a m) := by
  have hc : Continuous delta :=
    continuous_const.sub (continuous_subtypeVal.comp continuous_fourierChar)
  induction m with
  | zero => exact hc.measurable
  | succ m ih =>
    change Measurable (fun t : ℝ => delta t + (factor a : ℂ) * wave a m (t/2))
    exact hc.measurable.add (measurable_const.mul (ih.comp (by fun_prop : Measurable fun t : ℝ => t/2)))

theorem D_meas (σ : ℝ) (v : X) (N : ℕ) : Measurable (D σ v N) :=
  (wave_meas (2*σ) N).comp (continuous_const.inner continuous_id).measurable

theorem trial_reg (hu : Reg s U) (σ : ℝ) (v : X) (N : ℕ) : Reg s (trial σ v N U) := by
  have hb (i : ℕ) : ∃ L : ℝ, 0 < L ∧ ∀ t, ‖wave (2*σ) i t‖ ≤ L := by
    induction i with
    | zero => exact ⟨2,by norm_num,delta_two⟩
    | succ i ih =>
      obtain ⟨L,hL,he⟩ := ih
      have hp := factor_pos (2*σ)
      exact ⟨2+factor (2*σ)*L,by positivity,fun t => (norm_succ _ _ _).trans
        (add_le_add (delta_two t) (mul_le_mul_of_nonneg_left (he _) hp.le))⟩
  obtain ⟨L,hL,he⟩ := hb N
  have hm : Measurable (trial σ v N U) := (D_meas _ _ _).mul hu.meas
  refine ⟨hm,(hu.finite.const_mul (L^2)).mono' (mass_meas _ hm).aestronglyMeasurable ?_⟩
  filter_upwards with x
  rw [Real.norm_of_nonneg (mass_nn _ _ _),mass,trial,norm_mul,mul_left_comm,mul_pow]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (he _) 2) (sq_nonneg _)

end NonLocalLib.Application.N16.Gain
