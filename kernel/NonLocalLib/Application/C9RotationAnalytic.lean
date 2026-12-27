module

public import NonLocalLib.Application.C9RotationTwice
public import NonLocalLib.Application.C9RotationMoment
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Integral cancellation of powers for one-sided L² data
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

theorem fourier_bound (z : X → ℂ) (x : X) : ‖𝓕 z x‖ ≤ ∫ y, ‖z y‖ := by
  rw [← phaseIntegral]
  exact (norm_integral_le_integral_norm _).trans_eq (by simp only [norm_mul,phaseNorm,one_mul])

theorem Positive.moment {d : X} (hd : d ≠ 0) (hz : Positive d z) (hi : Integrable z)
    (U : Spectrum n) (he : (wave n U : X → ℂ) =ᵐ[volume] z) {m : ℕ} (hm : 2 ≤ m) :
    Integrable (fun x => (U x)^m) ∧ (∫ x, U x ^ m) = 0 := by
  have hd' := integral_wave hi he
  rw [twice U] at hd'
  have hx : ∀ᵐ x, 𝓕 z (-x) = U x := by
    filter_upwards [(Measure.measurePreserving_neg volume).quasiMeasurePreserving.ae hd',
      (Measure.measurePreserving_neg volume).quasiMeasurePreserving.ae (flip_ae U)]
      with x ha hb
    rw [← ha,hb,neg_neg]
  have hU : Integrable (fun x => U x ^ m) := by
    apply (((Lp.memLp U).integrable_norm_pow (by norm_num)).mul_const
      ((∫ x, ‖z x‖)^(m-2))).mono' ((Lp.stronglyMeasurable U).pow _).aestronglyMeasurable
    filter_upwards [hx] with x h
    rw [Pi.pow_apply,norm_pow]
    have le : ‖U x‖ ≤ ∫ y, ‖z y‖ := by rw [← h]; exact fourier_bound _ _
    exact (show ‖U x‖^m = ‖U x‖^2 * ‖U x‖^(m-2) by rw [← pow_add,Nat.add_sub_of_le hm]).le.trans
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) le _) (sq_nonneg _))
  obtain ⟨w,hw,hp,heq⟩ := hz.power hi (show 1 ≤ m by omega)
  have he' : (fun x => 𝓕 w (-x)) =ᵐ[volume] fun x => U x ^ m := by
    rw [heq]
    filter_upwards [hx] with x h
    rw [h]
  have hf : Integrable (𝓕 w) := by
    simpa [Function.comp_def] using (Measure.measurePreserving_neg volume).integrable_comp_of_integrable (hU.congr he'.symm)
  refine ⟨hU,?_⟩
  rw [← integral_congr_ae he',integral_neg_eq_self,hp.zero hd hw hf]

end NonLocalLib.Application.C9.Rotation
