module

public import NonLocalLib.Application.E7FifthWeak
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# E7 · Input from the regularization procedure

Caffarelli and Vázquez, arXiv:1001.0410v2 (2010), pp. 10–20.
Here we derive the scalar test formulation from the L¹ time
continuity in Theorem 4.1 and local weak convergence tested on
rectangles. A positive unit-mass local averaging of the datum
(possibly followed by a cutoff) has the required initial bound.
The family can be indexed by any nontrivial filter.
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.E7Fifth
open MeasureTheory Filter Topology Set Metric Module Real
open E12Energy
open scoped NNReal ENNReal RealInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]
    {a b c d k s r T t A B C L D M η δ μ α β : ℝ}
    {x y z e : E} {u : E → ℝ} {U : ℝ → E → ℝ}

variable {R l : ℝ} {S : Set E} {W : ℝ → E → ℝ}

theorem local_average {f g : E → ℝ} (h : ∀ x, ∃ w : E → ℝ,
    (∀ y, 0 ≤ w y) ∧ (∀ y, η < ‖x-y‖ → w y = 0) ∧ Integrable w ∧
    (∫ y, w y) = 1 ∧ Integrable (fun y => w y * f y) ∧
    g x ≤ ∫ y, w y * f y) : LocalData f g η := by
  intro x b hb
  obtain ⟨w,hn,hs,hi,h₁,h₂,hg⟩ := h x
  refine hg.trans ((integral_mono h₂ (hi.mul_const b) ?_).trans_eq ?_)
  · intro y
    by_cases hy : ‖x-y‖ ≤ η
    · exact mul_le_mul_of_nonneg_left (hb _ hy) (hn _)
    simp only [hs _ (not_le.mp hy),zero_mul,le_refl]
  rw [integral_mul_const,h₁,one_mul]

theorem from_net {ι : Type*} {F : Filter ι} [F.NeBot]
    (V : ℝ → Lp ℝ 1 (volume : Measure E)) (hV : ContinuousOn V (Ici 0))
    (hU : ∀ t > 0, U t =ᵐ[volume] ⇑(V t))
    (W : ι → ℝ → E → ℝ) (δ μ r : ι → ℝ)
    (hδ : Tendsto δ F (𝓝 0)) (hμ : Tendsto μ F (𝓝 0)) (hr : Tendsto r F (𝓝 0))
    (hs : ∀ᶠ i in F, Smooth s c k (δ i) (μ i) L (W i))
    (h₀ : ∀ᶠ i in F, LocalData (U 0) (W i 0) (r i))
    (hw : ∀ l t, 0 < l → l < t → ∀ S : Set E, MeasurableSet S →
      ∀ R, S ⊆ closedBall (0:E) R →
      Tendsto (fun i => box (W i) l t S) F (𝓝 (box U l t S))) :
    FromRegularized s c k L U := by
  refine ⟨fun t ht => (L1.integrable_coeFn (V t)).congr (hU t ht).symm,?_,?_⟩
  · intro S _ _ _
    refine (((continuous_setIntegral S).comp_continuousOn hV).mono
      Ioi_subset_Ici_self).congr ?_
    intro t ht
    exact integral_congr_ae (ae_restrict_of_ae (hU _ ht))
  intro l t hl ht S hm R hS η hη
  obtain ⟨i,hi,hd,hj,hk,hg,hb⟩ := (hs.and ((hδ.eventually (gt_mem_nhds hη)).and
    ((hμ.eventually (gt_mem_nhds hη)).and ((hr.eventually (gt_mem_nhds hη)).and
      (h₀.and (Metric.tendsto_nhds.mp (hw l t hl ht S hm R hS) η hη)))))).exists
  refine ⟨δ i,μ i,W i,hd.le,hj.le,hi,?_,?_⟩
  · intro x b hx
    exact hg x b (fun y hy => hx y (hy.trans hk.le))
  rw [← Real.dist_eq,dist_comm]
  exact hb.le

#print axioms local_average
#print axioms from_net

end NonLocalLib.Application.E7Fifth
