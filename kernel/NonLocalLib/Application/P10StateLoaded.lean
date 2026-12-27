module

public import NonLocalLib.Application.P10StateSmooth
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Inhomogeneous acceleration and diagonal reconstruction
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


variable [CompleteSpace V] [CompleteSpace U] [CompleteSpace Z]

theorem loaded_motion (Q F : Consistent R) (hq : ∀ n u,
    Q.micro n (R.sample n u) = R.sample n (Q.regular u))
    (ht : 0 < t) (hb : ContinuousOn b (Icc 0 t)) (x y : U) :
    ∃ u v, ContDiffOn ℝ 2 u (Icc 0 t) ∧
      System (Q.regular.comp F.regular) 0 (Q.regular ∘ b) x y t u v ∧
      System (Q.effective.comp F.effective) 0 (Q.effective ∘ R.embed ∘ b)
        (R.embed x) (R.embed y) t (R.embed ∘ u) (R.embed ∘ v) ∧
      (∀ w z, System (Q.effective.comp F.effective) 0 (Q.effective ∘ R.embed ∘ b)
        (R.embed x) (R.embed y) t w z →
        EqOn w (R.embed ∘ u) (Icc 0 t) ∧ EqOn z (R.embed ∘ v) (Icc 0 t)) ∧
      ∀ w z : ℕ → ℝ → V, (∀ n, System ((Q.micro n).comp (F.micro n)) 0
        (Q.micro n ∘ R.sample n ∘ b) (R.sample n x) (R.sample n y) t (w n) (z n)) →
        ∀ s ∈ Icc 0 t, Tendsto (fun n => ‖w n s - R.sample n (u s)‖) atTop (𝓝 0) := by
  have h := reconstruct_motion (Q.comp F) ht (Q.regular.continuous.comp_continuousOn hb) x y
  have he : Q.effective ∘ R.embed ∘ b = R.embed ∘ Q.regular ∘ b :=
    funext fun s => Q.compatible _
  have hm (n) : Q.micro n ∘ R.sample n ∘ b = R.sample n ∘ Q.regular ∘ b :=
    funext fun s => hq _ _
  rw [Q.composition] at h
  simp_rw [he,hm]
  exact h

omit [CompleteSpace U] in
theorem density_equation (Q P L : U →L[ℝ] U) (inv : ∀ x, P (Q x) = x)
    (h : System (Q.comp L) 0 (Q ∘ b) x y t u v) :
    ∀ s ∈ Icc 0 t, ∃ a, HasDerivWithinAt v a (Icc 0 t) s ∧ P a = L (u s) + b s := by
  intro s hs
  refine ⟨_,h.second s hs,?_⟩
  rw [ContinuousLinearMap.comp_apply,Function.comp_apply,map_add,inv,inv]

end NonLocalLib.Application.P10.Periodic.State
