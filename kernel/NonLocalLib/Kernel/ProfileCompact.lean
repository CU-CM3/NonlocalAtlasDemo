module

public import NonLocalLib.Kernel.ProfileProjection
public import NonLocalLib.Kernel.SquareLoad
public import NonLocalLib.Kernel.ProfileJump
public import NonLocalLib.Kernel.SequenceSpan
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Weak-to-strong continuity of the gain operator on bounded sets
-/

@[expose] public section
noncomputable section

namespace NonLocalLib.Kernel.ProfileFlow

open MeasureTheory Filter Topology Metric Set
open scoped ENNReal NNReal RealInnerProductSpace Classical

open NonLocalLib.Kernel.Semigroup Jump.Square Real

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsFiniteMeasure μ]
  {k : Jump.Rate X} {d : X → ℝ} {A : Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ}

variable {v w : Lp ℝ 2 μ} {b : ℝ}
open RayleighFlow

def Gain (k : Jump.Rate X) (A : Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ) :=
  ∀ u, ∀ᵐ x ∂μ, A u x = spread k u x

omit [IsFiniteMeasure μ] in
theorem Acts.gain (h : Acts k (fun _ => 1) A) : Gain k (shift A 1) := by
  intro u
  simpa only [sub_self,zero_mul,sub_zero] using h.shifted 1 u

theorem Gain.compact (h : Gain k A) {u : ℕ → Lp ℝ 2 μ}
    (hu : ∀ n, ‖u n‖ ≤ 1) (hw : ‖w‖ ≤ 1)
    (ht : ∀ y, Tendsto (fun n => ⟪u n,y⟫) atTop (𝓝 ⟪w,y⟫)) :
    Tendsto (fun n => A (u n)) atTop (𝓝 (A w)) := by
  let g := fun n => u n - w
  let f := fun n x => (spread k (g n) x)^2
  have hf (n) : (fun x => (A (g n) x)^2) =ᵐ[μ] f n := (h _).mono fun _ hx => congrArg (·^2) hx
  let C := SquareOrder.ceiling μ k
  have hn : 0 ≤ C := norm_nonneg _
  have hl : Tendsto (fun n => ∫ x, f n x ∂μ) atTop (𝓝 (∫ _ : X, (0:ℝ) ∂μ)) := by
    refine tendsto_integral_of_dominated_convergence (fun _ => (C*2)^2)
      (fun n => ?_) (integrable_const _) (fun n => ?_) ?_
    · exact (((Lp.aestronglyMeasurable _).aemeasurable.pow_const 2).aestronglyMeasurable.congr (hf n))
    · filter_upwards with x
      have hm : ‖g n‖ ≤ 2 := by linarith [(norm_sub_le _ _).trans (add_le_add (hu n) hw)]
      unfold f
      rw [Real.norm_of_nonneg (sq_nonneg _),← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) ((row_estimate k _ _).trans
        (mul_le_mul_of_nonneg_left hm hn)) _
    filter_upwards with x
    have hz : Tendsto (fun n => spread k (g n) x) atTop (𝓝 0) := by
      simp only [g,row_pair,inner_sub_left]
      simpa using (ht ((row_mem k x).toLp _)).sub_const ⟪w,(row_mem k x).toLp _⟫
    simpa only [zero_pow (by decide : 2 ≠ 0)] using hz.pow 2
  rw [integral_zero] at hl
  have he (n) : (∫ x, f n x ∂μ) = ‖A (u n) - A w‖^2 := by
    rw [← map_sub,← real_inner_self_eq_norm_sq,L2.inner_def]
    apply integral_congr_ae
    filter_upwards [hf n] with x hx
    rw [← hx,Real.inner_apply,sq]
  rw [tendsto_iff_norm_sub_tendsto_zero]
  simpa [he] using hl.sqrt

end NonLocalLib.Kernel.ProfileFlow
