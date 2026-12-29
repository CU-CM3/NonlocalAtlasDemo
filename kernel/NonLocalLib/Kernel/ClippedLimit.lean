module
public import NonLocalLib.Kernel.BondBlend
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Uniform quadratic bounds and clipped convergence on a finite measure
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

theorem clip_int [IsFiniteMeasure ν] (h : AEStronglyMeasurable F ν) :
    Integrable (fun x => clipped (F x)) ν := by
  have hm : AEStronglyMeasurable (fun x => clipped (F x)) ν :=
    (show Continuous clipped by unfold clipped; fun_prop).comp_aestronglyMeasurable h
  exact (integrable_const (μ := ν) (1:ℝ)).mono' hm (.of_forall fun x => by
    rw [Real.norm_eq_abs,abs_of_nonneg (clipped_nonneg _)]
    exact min_le_left _ _)

theorem zero_of_scaled {r : ℕ → ℝ} (hn : ∀ n, 0 ≤ r n)
    (B : ℝ) (h : ∀ η > (0:ℝ), ∀ᶠ n in atTop, r n ≤ η*B) : Tendsto r atTop (𝓝 0) := by
  refine tendsto_order.2 ⟨fun a ha => .of_forall fun n => ha.trans_le (hn n),?_⟩
  intro b hb
  have ht : 0 < b / (|B| + 1) := by positivity
  filter_upwards [h _ ht] with n hi
  exact hi.trans_lt ((mul_lt_mul_of_pos_left ((le_abs_self B).trans_lt (lt_add_one _)) ht).trans_eq
    (div_mul_cancel₀ _ (by positivity)))

/-- Convergence to zero measured by the bounded distance min(1,|t|).
Only finite measures are used in the convergence arguments. -/
structure Small (ν : Measure α) (A : ℕ → α → ℝ) : Prop where
  meas : ∀ n, AEStronglyMeasurable (A n) ν
  limit : Tendsto (fun n => ∫ x, clipped (A n x) ∂ν) atTop (𝓝 0)

theorem Small.add [IsFiniteMeasure ν] (ha : Small ν A) (hb : Small ν R) :
    Small ν (fun n x => A n x + R n x) := by
  refine ⟨fun n => (ha.meas n).add (hb.meas n),?_⟩
  have ht := ha.limit.add hb.limit
  rw [add_zero] at ht
  refine squeeze_zero (fun _ => integral_nonneg fun _ => clipped_nonneg _) ?_ ht
  intro n
  have h₁ := clip_int (ha.meas n)
  have h₂ := clip_int (hb.meas n)
  rw [← integral_add h₁ h₂]
  exact integral_mono (clip_int ((ha.meas n).add (hb.meas n))) (h₁.add h₂)
    fun _ => clipped_add _ _

theorem Small.scale [IsFiniteMeasure ν] (ha : Small ν A) (C : ℝ) :
    Small ν (fun n x => C * A n x) := by
  refine ⟨fun n => (ha.meas n).const_mul C,?_⟩
  have ht := ha.limit.const_mul (max 1 |C|)
  rw [mul_zero] at ht
  refine squeeze_zero (fun _ => integral_nonneg fun _ => clipped_nonneg _) ?_ ht
  intro n
  rw [← integral_const_mul]
  refine integral_mono (clip_int ((ha.meas n).const_mul C))
    ((clip_int (ha.meas n)).const_mul _) (fun x => ?_)
  change clipped (C * A n x) ≤ max 1 |C| * clipped (A n x)
  unfold clipped
  rw [abs_mul]
  rcases le_total 1 |A n x| with h|h
  · rw [min_eq_left h,mul_one]
    exact (min_le_left _ _).trans (le_max_left _ _)
  rw [min_eq_right h]
  exact (min_le_right _ _).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (abs_nonneg _))

#print axioms clip_int
#print axioms zero_of_scaled
#print axioms Small.add
#print axioms Small.scale

end NonLocalLib.Kernel.BondPassage
