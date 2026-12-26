module

public import NonLocalLib.Application.E6ContinueFixed
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# E6 · Local Bochner square-integrability of the pressure gradients

All scalar observations of the gradient are continuous. Its squared
norm is monotone, hence has only countably many discontinuities.
At all remaining times the Hilbert identity gives strong continuity,
so the gradient is strongly measurable up to a null set.
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.E6Continue
open MeasureTheory Filter Topology Real Set
open E6Mild E6MildTests E6StepMoment E5Tests
open NonLocalLib.Kernel ImplicitFlow ContractiveExtension
open scoped NNReal ENNReal RealInnerProductSpace


variable {X : Type*} [MeasurableSpace X] {μ : Measure X} {κ : Measure (X × X)}
    {m a b t B : ℝ} {G : ℝ → Energy κ} {U : ℝ → Lp ℝ 1 μ}

theorem Strip.uniform (h : Strip μ κ m a U G B) (ht : a ≤ t) :
    ‖G t‖^2 ≤ ‖G a‖^2 := by
  rcases ht.eq_or_lt with rfl | hh
  · exact le_rfl
  exact h.monotone a le_rfl _ hh

theorem Strip.weak (h : Strip μ κ m a U G B) (hκ : κ ≪ μ.prod μ)
    (hm : 0 < m) (hu : Continuous U) (W : Energy κ) :
    ContinuousOn (fun r => ⟪G r,W⟫) (Ici a) := by
  intro t ht
  rw [ContinuousWithinAt,Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨δ,hδ,hd⟩ := weak_close hκ hm (h.lift t ht) W (‖G a‖^2) hε
  filter_upwards [self_mem_nhdsWithin,
    (Metric.tendsto_nhds.mp (hu.tendsto t) _ hδ).filter_mono nhdsWithin_le_nhds] with r hr hr'
  rw [Real.dist_eq]
  exact hd _ _ (h.lift r hr) (h.uniform hr) hr'

theorem Strip.bochner (h : Strip μ κ m a U G B) (hκ : κ ≪ μ.prod μ)
    (hm : 0 < m) (hu : Continuous U) (b : ℝ) :
    MemLp G 2 (volume.restrict (Ioc a b)) := by
  have h₀ : AntitoneOn (fun t => ‖G t‖^2) (Ici a) := by
    intro r hr t _ hrt
    rcases hrt.eq_or_lt with rfl|hlt
    · exact le_rfl
    exact h.monotone r hr t hlt
  let S := {t | t ∈ Ici a ∧ ¬ContinuousWithinAt (fun s => ‖G s‖^2) (Ici a) t}
  have hS : S.Countable := h₀.countable_not_continuousWithinAt
  have he : Ioc a b =ᵐ[volume] (Ioc a b \ S) := by
    filter_upwards [hS.ae_notMem volume] with t ht
    exact ⟨fun h => ⟨h,ht⟩,fun h => h.1⟩
  have hG : ContinuousOn G (Ioc a b \ S) := by
    intro t ht
    have ht' : t ∈ Ici a := ht.1.1.le
    have hn : ContinuousWithinAt (fun s => ‖G s‖^2) (Ici a) t :=
      Classical.byContradiction fun hn => ht.2 ⟨ht',hn⟩
    have hw := h.weak hκ hm hu (G t) t ht'
    have hsq : ContinuousWithinAt (fun s => ‖G s-G t‖^2) (Ici a) t := by
      simp only [norm_sub_sq_real]
      exact (hn.sub (continuousWithinAt_const.mul hw)).add continuousWithinAt_const
    have hlim : Tendsto (fun s => ‖G s-G t‖) (𝓝[Ici a] t) (𝓝 0) := by
      have hl := (Real.continuous_sqrt.tendsto _).comp hsq
      simpa only [Function.comp_def,Real.sqrt_sq (norm_nonneg _),sub_self,norm_zero,Real.sqrt_sq (le_refl (0:ℝ))] using hl
    rw [ContinuousWithinAt,tendsto_iff_dist_tendsto_zero]
    simp only [dist_eq_norm]
    exact hlim.mono_left (nhdsWithin_mono _ fun _ hr => hr.1.1.le)
  apply MemLp.of_bound _ (√(‖G a‖^2))
  · filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    exact Real.le_sqrt_of_sq_le (h.uniform ht.1.le)
  rw [Measure.restrict_congr_set he]
  exact hG.aestronglyMeasurable (measurableSet_Ioc.diff hS.measurableSet)

#print axioms Strip.bochner

end NonLocalLib.Application.E6Continue
