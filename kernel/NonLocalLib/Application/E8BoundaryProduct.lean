module

public import NonLocalLib.Application.E8BoundaryEstimate
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Control a bounded field multiplied by a thin cutoff
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.E8.Boundary
open MeasureTheory Filter Topology Set Metric
open Real
open scoped ENNReal NNReal Classical BigOperators

open scoped RealInnerProductSpace ContDiff
open C10 (Space)
open NonLocalLib.Kernel

variable {n : ℕ} {s a d r R B t δ ε K L : ℝ} {k m : ℕ}
local notation "X" => Space n

variable {u f g : Space n → ℝ} {x y v c h : Space n} {Ω S : Set (Space n)}

theorem bounded_product (hu : Whole s u) (hB : ∀ x, |u x| ≤ B) (hf : Whole s f)
    (hp : ∀ x, |f x| ≤ 1) :
    Whole s (u*f) ∧ energy s (u*f) ≤ 2 * energy s u + 2 * B^2 * sq (pairs n) (jump s f) := by
  have hm := hu.meas.mul hf.meas
  have hi : MemLp (u*f) 2 volume := by
    apply hu.field.mono hm.aestronglyMeasurable
    filter_upwards with x
    rw [Pi.mul_apply,norm_mul,Real.norm_eq_abs (f x)]
    exact mul_le_of_le_one_right (norm_nonneg _) (hp _)
  have hl : sq volume (u*f) ≤ sq volume u := by
    apply integral_mono (sq_int hi) (sq_int hu.field)
    intro x
    simp only [Pi.mul_apply,mul_pow]
    exact mul_le_of_le_one_right (sq_nonneg _) (by
      rw [← sq_abs]
      exact pow_le_one₀ (abs_nonneg _) (hp x))
  let A := fun z : X × X => jump s u z * f (z.1+z.2)
  let G := fun z : X × X => u z.1 * jump s f z
  have hm₁ := jump_meas hu.meas s
  have hm₂ := jump_meas hf.meas s
  have h₁ : MemLp A 2 (pairs n) := by
    apply hu.diff.mono ((hm₁.mul (hf.meas.comp (measurable_fst.add measurable_snd))).aestronglyMeasurable)
    filter_upwards with z
    change ‖jump s u z * f (z.1 + z.2)‖ ≤ ‖jump s u z‖
    rw [norm_mul,Real.norm_eq_abs (f _)]
    exact mul_le_of_le_one_right (norm_nonneg _) (hp _)
  have hbn := (abs_nonneg _).trans (hB 0)
  have h₂ : MemLp G 2 (pairs n) := by
    apply (hf.diff.const_mul B).mono
      (((hu.meas.comp measurable_fst).mul hm₂).aestronglyMeasurable)
    filter_upwards with z
    change ‖u z.1 * jump s f z‖ ≤ ‖B * jump s f z‖
    rw [norm_mul,norm_mul,Real.norm_eq_abs,Real.norm_of_nonneg hbn]
    exact mul_le_mul_of_nonneg_right (hB _) (norm_nonneg _)
  have he : jump s (u*f) = A + G := by
    funext z
    simp only [jump,A,G,Pi.add_apply,Pi.mul_apply]
    ring
  have ha : sq (pairs n) A ≤ sq (pairs n) (jump s u) := by
    refine integral_mono (sq_int h₁) (sq_int hu.diff) (fun z => ?_)
    unfold A
    rw [mul_pow]
    exact mul_le_of_le_one_right (sq_nonneg _) (by
      rw [← sq_abs]
      exact pow_le_one₀ (abs_nonneg _) (hp _))
  have hg : sq (pairs n) G ≤ B^2 * sq (pairs n) (jump s f) := by
    rw [← sq_scale]
    refine integral_mono (sq_int h₂) (sq_int (hf.diff.const_mul B)) (fun z => ?_)
    unfold G
    rw [mul_pow,mul_pow]
    exact mul_le_mul_of_nonneg_right (by
      rw [← sq_abs (u z.1)]
      exact pow_le_pow_left₀ (abs_nonneg _) (hB _) _) (sq_nonneg _)
  refine ⟨⟨hm,hi,he.symm ▸ h₁.add h₂⟩,?_⟩
  unfold energy
  rw [he]
  linarith only [sq_add h₁ h₂,hg,ha,hl,sq_nn volume u]

end NonLocalLib.Application.E8.Boundary
