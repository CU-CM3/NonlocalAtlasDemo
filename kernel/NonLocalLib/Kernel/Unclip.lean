module
public import NonLocalLib.Kernel.ClippedLimit
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Passing from a bounded error to its integral
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Kernel.BondPassage
open MeasureTheory Filter Topology Set Metric
open scoped ENNReal NNReal RealInnerProductSpace
open NonLocalLib.Kernel.SliceLimit
variable {f p J : ℝ → ℝ} {a b s t r C B K M ε η : ℝ} {m : ℕ}
variable {α : Type*} [MeasurableSpace α] {ν : Measure α}
variable {F G : α → ℝ} {A R : ℕ → α → ℝ}

theorem Small.rewrite (h : Small ν A)
    (he : ∀ n x, A n x = R n x) : Small ν R := by
  rwa [← show A = R from funext fun n => funext (he n)]

theorem Small.from_cost [IsFiniteMeasure ν]
    (hm : ∀ n, AEStronglyMeasurable (A n) ν)
    (hi : ∀ n, Integrable (R n) ν) (hb : ∀ n, (∫ x, R n x ∂ν) ≤ B)
    (h : ∀ η > (0:ℝ), ∀ᶠ n in atTop, ∀ᵐ x ∂ν, clipped (A n x) ≤ η*(1+R n x)) :
    Small ν A := by
  refine ⟨hm,zero_of_scaled (fun _ => integral_nonneg fun _ => clipped_nonneg _)
    (ν.real univ + B) ?_⟩
  intro η hη
  filter_upwards [h η hη] with n hn
  have hi' := (integrable_const (μ := ν) (1:ℝ)).add (hi n)
  refine (integral_mono_ae (clip_int (hm n)) (hi'.const_mul η) hn).trans ?_
  simp only [Pi.add_apply,integral_const_mul]
  rw [integral_add (integrable_const _) (hi n),integral_const,smul_eq_mul,mul_one]
  exact mul_le_mul_of_nonneg_left (by gcongr; exact hb n) hη.le

theorem unclip (hη : 0 < η) (s : ℝ) :
    |s| ≤ (1+1/η)*clipped s + η*s^2 := by
  unfold clipped
  rcases le_total 1 |s| with h|h
  · rw [min_eq_left h,mul_one]
    have he : (0:ℝ) ≤ (η*|s| - 1)^2 / η := by positivity
    rw [show (η*|s| - 1)^2 / η = η*|s|^2 - 2*|s| + 1/η by field_simp; ring,sq_abs] at he
    linarith
  rw [min_eq_right h]
  nlinarith [show 0 ≤ (1/η)*|s| by positivity,show 0 ≤ η*s^2 by positivity]

theorem Small.l1 [IsFiniteMeasure ν] (h : Small ν A)
    (hi : ∀ n, MemLp (A n) 2 ν) (hb : ∀ n, (∫ x, (A n x)^2 ∂ν) ≤ B) :
    Tendsto (fun n => ∫ x, |A n x| ∂ν) atTop (𝓝 0) := by
  refine zero_of_scaled (fun _ => integral_nonneg fun _ => abs_nonneg _) (1+B) ?_
  intro η hη
  have ht := h.limit.const_mul (1 + 1/η)
  rw [mul_zero] at ht
  filter_upwards [ht.eventually (gt_mem_nhds hη)] with n hn
  have h₁ := (clip_int (h.meas n)).const_mul (1+1/η)
  have h₂ := (hi n).integrable_sq.const_mul η
  refine (integral_mono ((hi n).integrable (by norm_num)).abs (h₁.add h₂) (fun x => unclip hη _)).trans ?_
  simp only [Pi.add_apply]
  rw [integral_add h₁ h₂,integral_const_mul,integral_const_mul]
  linarith only [show (1+1/η)*(∫ x, clipped (A n x) ∂ν) < η from hn,
    mul_le_mul_of_nonneg_left (hb n) hη.le]

#print axioms Small.rewrite
#print axioms Small.from_cost
#print axioms unclip
#print axioms Small.l1

end NonLocalLib.Kernel.BondPassage
