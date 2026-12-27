module

public import NonLocalLib.Application.P10Reconstruction
public import NonLocalLib.Application.P10StateDiagonal
public import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Classical second-order regularity and the full weak space
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.P10.Periodic.State
open MeasureTheory Filter Topology Set Metric
open scoped ENNReal NNReal RealInnerProductSpace

open NonLocalLib.Kernel.LinearEvolution NonLocalLib.Kernel.SecondOrder
variable {V U Z : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup U] [NormedSpace ℝ U] [NormedAddCommGroup Z] [NormedSpace ℝ Z]

variable {R : Bridge U V Z} {t : ℝ}
    {A : U →L[ℝ] U} {x y : U} {u v b : ℝ → U}


theorem smooth_motion (ht : 0 < t) (hb : ContinuousOn b (Icc 0 t))
    (h : System A 0 b x y t u v) : ContDiffOn ℝ 2 u (Icc 0 t) := by
  have hs := uniqueDiffOn_Icc ht
  have hc : ContinuousOn (fun s => A (u s) + b s) (Icc 0 t) :=
    (A.continuous.comp_continuousOn h.continuous_position).add hb
  have hv : ContDiffOn ℝ (0+1) v (Icc 0 t) := by
    apply (contDiffOn_succ_iff_derivWithin hs).mpr
    refine ⟨fun s h₁ => (h.second s h₁).differentiableWithinAt,by simp,?_⟩
    exact contDiffOn_zero.mpr (hc.congr fun s h₁ => (h.second s h₁).derivWithin (hs s h₁))
  change ContDiffOn ℝ (1+1) u (Icc 0 t)
  apply (contDiffOn_succ_iff_derivWithin hs).mpr
  refine ⟨fun s h₁ => (h.first s h₁).differentiableWithinAt,by simp,?_⟩
  rw [zero_add] at hv
  apply hv.congr
  intro s h₁
  simpa only [Pi.zero_apply,add_zero] using (h.first s h₁).derivWithin (hs s h₁)

theorem lift_motion [CompleteSpace Z] (F : Consistent R)
    (h : System F.regular 0 b x y t u v) :
    System F.effective 0 (R.embed ∘ b) (R.embed x) (R.embed y) t
      (R.embed ∘ u) (R.embed ∘ v) := by
  refine ⟨congrArg R.embed h.position,congrArg R.embed h.velocity,?_,?_⟩
  · intro s hs
    simpa only [Function.comp_apply,Pi.zero_apply,map_add,map_zero] using
      R.embed.hasFDerivAt.comp_hasDerivWithinAt s (h.first s hs)
  · intro s hs
    simpa only [Function.comp_apply,map_add,F.compatible] using
      R.embed.hasFDerivAt.comp_hasDerivWithinAt s (h.second s hs)

variable [CompleteSpace V] [CompleteSpace U] [CompleteSpace Z]

/-- A regular solution is also the unique solution after extension to
the full product space. The load and both initial data are sampled. -/
theorem reconstruct_motion (F : Consistent R) (ht : 0 < t)
    (hb : ContinuousOn b (Icc 0 t)) (x y : U) :
    ∃ u v, ContDiffOn ℝ 2 u (Icc 0 t) ∧ System F.regular 0 b x y t u v ∧
      System F.effective 0 (R.embed ∘ b) (R.embed x) (R.embed y) t
        (R.embed ∘ u) (R.embed ∘ v) ∧
      (∀ w z, System F.effective 0 (R.embed ∘ b) (R.embed x) (R.embed y) t w z →
        EqOn w (R.embed ∘ u) (Icc 0 t) ∧ EqOn z (R.embed ∘ v) (Icc 0 t)) ∧
      ∀ w z : ℕ → ℝ → V, (∀ n, System (F.micro n) 0 (R.sample n ∘ b)
        (R.sample n x) (R.sample n y) t (w n) (z n)) →
        ∀ s ∈ Icc 0 t, Tendsto (fun n => ‖w n s - R.sample n (u s)‖) atTop (𝓝 0) := by
  have h := trajectory_system F.regular (c := 0) continuousOn_const hb x y
  have he := lift_motion F h
  refine ⟨_,_,smooth_motion ht hb h,h,he,fun w z h' =>
    h'.unique he continuousOn_const (R.embed.continuous.comp_continuousOn hb),?_⟩
  intro w z hw s hs
  obtain ⟨c,hc⟩ := F.uniform
  have hx := P10Reconstruction.secondReconstruction hc R.contract F.strong h hw hs
  exact squeeze_zero (fun n => norm_nonneg _) (fun n => le_max_left _ _) hx

end NonLocalLib.Application.P10.Periodic.State
