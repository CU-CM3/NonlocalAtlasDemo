module

public import NonLocalLib.Application.C7InteriorSpectrum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# C7 · The radial test in Fourier coordinates
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.C7.Interior
open MeasureTheory Filter Topology Set Metric
open Real
open scoped ENNReal NNReal Classical BigOperators

open scoped RealInnerProductSpace
open C9 C9.Dirichlet E6Continue.Spectral

variable {n : ℕ} {s b : ℝ}
local notation "X" => C9.Space n

variable {g : C9.Space n → ℝ}


def mark (g : X → ℝ) (ξ : X) := ∫ z, g z * phase z ξ

theorem phase_le (z ξ : X) : phase z ξ ≤ 4 := by
  unfold phase
  refine (pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le _ _) 2).trans ?_
  rw [Circle.norm_coe,norm_one]
  norm_num

theorem mark_nn (G : Weight s g) (ξ : X) : 0 ≤ mark g ξ :=
  integral_nonneg (fun z => mul_nonneg (G.nn z) (sq_nonneg _))

theorem mark_meas (G : Weight s g) : Measurable (mark g) := by
  have hm : Measurable (fun p : X × X => g p.1 * phase p.1 p.2) :=
    (G.meas.comp measurable_fst).mul phase_cont.measurable
  exact (hm.stronglyMeasurable.integral_prod_left' (μ := volume)).measurable

theorem phase_swap (G : Weight s g) {F : X → ℝ}
    (hm : Measurable F) (hi : Integrable F) (hn : ∀ ξ, 0 ≤ F ξ) :
    Integrable (fun ξ => mark g ξ * F ξ) ∧
    (∫ z, g z * ∫ ξ, phase z ξ * F ξ) = ∫ ξ, mark g ξ * F ξ := by
  let J (z ξ : X) := g z * (phase z ξ * F ξ)
  have hj : Integrable (Function.uncurry J) (volume.prod volume) := by
    refine (G.int.mul_prod (hi.const_mul 4)).mono_nonneg
      ((G.meas.comp measurable_fst).mul (phase_cont.measurable.mul
        (hm.comp measurable_snd))).aestronglyMeasurable ?_ ?_
    · exact Eventually.of_forall fun p => mul_nonneg (G.nn _) (mul_nonneg (sq_nonneg _) (hn _))
    exact Eventually.of_forall fun p => mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right (phase_le _ _) (hn _)) (G.nn _)
  have he : (fun ξ => mark g ξ * F ξ) = fun ξ => ∫ z, J z ξ := by
    funext ξ
    unfold mark J
    rw [← integral_mul_const]
    simp_rw [mul_assoc]
  rw [he,← integral_integral_swap hj]
  refine ⟨hj.integral_prod_right,?_⟩
  simp only [J,integral_const_mul]

theorem Weight.spectral (G : Weight s g) (U : VectorField n) :
    Integrable (fun ξ => mark g ξ * density U ξ) ∧
    ⟪U,op g U⟫ = ∫ ξ, mark g ξ * density U ξ := by
  obtain ⟨hi,he⟩ := phase_swap G (density_meas U) (density_int U).1 (density_nn U)
  rw [G.pos_pair,← he]
  refine ⟨hi,integral_congr_ae (Eventually.of_forall fun z => ?_)⟩
  dsimp only
  rw [← (density_int (diff z U)).2,integral_congr_ae (density_diff z U)]

theorem Weight.spectral_sq (G : Weight s g) (U : VectorField n) :
    Integrable (fun ξ => mark g ξ ^ 2 * density U ξ) ∧
    ‖op g U‖^2 = ∫ ξ, mark g ξ ^ 2 * density U ξ := by
  obtain ⟨hi,he⟩ := phase_swap G ((mark_meas G).mul (density_meas U)) (G.spectral U).1
    (fun ξ => mul_nonneg (mark_nn G ξ) (density_nn U ξ))
  simp only [Pi.mul_apply,← mul_assoc,← sq] at hi he
  rw [G.op_sq,← he]
  refine ⟨hi,integral_congr_ae (Eventually.of_forall fun z => ?_)⟩
  dsimp only
  rw [(G.spectral (diff z U)).2]
  congr 1
  apply integral_congr_ae
  filter_upwards [density_diff z U] with ξ h
  rw [h]
  ring

#print axioms Weight.spectral_sq

end NonLocalLib.Application.C7.Interior
