module

public import NonLocalLib.Application.E6ContinueTime
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# E6 · Comparison of any weak trajectory with one resolvent step

Use only L¹ continuity, a locally Bochner-square-integrable pressure
gradient defined almost everywhere in positive time, and the integrated
spatial test identity. The clipped-pressure entropy and its backward
increment yield a scalar comparison for the L¹ distance.
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.E6Continue
open MeasureTheory Filter Topology Real Set
open E6Mild E6MildTests E6StepMoment E5Tests
open NonLocalLib.Kernel ImplicitFlow ContractiveExtension
open scoped NNReal ENNReal RealInnerProductSpace


namespace Entropy

open E6TimePairing Density Module
open scoped ContDiff

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] [Nontrivial E]
    {μ : Measure E} [μ.IsAddHaarMeasure] {σ c m r δ a b : ℝ}
    {u v y g f : Lp ℝ 1 μ} {P V Q H : Energy (jumps μ σ c)}

/-- The fixed-spatial-test consequences of the weak equation. This imposes
no bounds on the state, no initial moment and no differentiability in time. -/
structure Input (μ : Measure E) (κ : Measure (E × E)) (m : ℝ)
    (U : ℝ → Lp ℝ 1 μ) (G : ℝ → Energy κ) : Prop where
  time : Continuous U
  power : ∀ᵐ t : ℝ, 0 < t → Power κ m (U t) (G t)
  square : ∀ a b : ℝ, 0 < a → a ≤ b → MemLp G 2 (volume.restrict (Ioc a b))
  fixed : ∀ a b : ℝ, 0 < a → a ≤ b →
    SmoothIdentity μ κ ((U a : E → ℝ)-(U b : E → ℝ)) (∫ t in Ioc a b, G t)

variable {U : ℝ → Lp ℝ 1 μ} {G : ℝ → Energy (jumps μ σ c)}

theorem Input.approximate (h : Input μ (jumps μ σ c) m U G)
    (hσ : σ ∈ Ioo (0:ℝ) 2) (hc : 0 < c) (hm : 0 < m) (hδ : 0 < δ) (hr : 0 < r)
    (hs : E6Jump.Step μ (jumps μ σ c) m r v g V) (ha : 0 < a) (hb : a ≤ b) :
    phi m δ v (U b) - phi m δ v (U a) ≤
      ∫ t in Ioc a b, (dist (U t) g - phi m δ v (U t))/r := by
  have hi : MemLp ((Ioc (a/2) b).indicator G) 2 volume :=
    (memLp_indicator_iff_restrict measurableSet_Ioc.nullMeasurableSet).mpr
      (h.square (a/2) b (half_pos ha) ((half_le_self ha.le).trans hb))
  let A := hi.toLp _
  have he : ∀ᵐ t : ℝ, t ∈ Ioc (a/2) b → A t = G t := by
    filter_upwards [hi.coeFn_toLp] with t ht ht'
    exact ht.trans (indicator_of_mem ht' _)
  have hp := (phi_continuous hm δ v).comp h.time
  apply integrate_error A hδ hp (((h.time.dist continuous_const).sub hp).div_const r) hb
  filter_upwards [self_mem_nhdsWithin,(gt_mem_nhds (half_pos ha)).filter_mono nhdsWithin_le_nhds]
    with k hk hk'
  have hk₀ : 0 < k := hk
  filter_upwards [ae_restrict_mem measurableSet_Ioc,ae_restrict_of_ae he,
    ae_restrict_of_ae h.power] with t ht ht' hp'
  have ht₀ : 0 < t := ha.trans ht.1
  have ht₁ : a/2 ≤ t-k := by linarith only [ht.1,hk']
  have hl : Power (jumps μ σ c) m (U t) (A t) := by
    rw [ht' ⟨(half_le_self ha.le).trans_lt ht.1,ht.2⟩]
    exact hp' ht₀
  apply backward hσ hc hm hδ hr hs hk₀ hl
  have hI : (∫ s in Ioc (t-k) t, A s) = ∫ s in Ioc (t-k) t, G s := by
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioc,ae_restrict_of_ae he] with s hx hy
    exact hy ⟨ht₁.trans_lt hx.1,hx.2.trans ht.2⟩
  rw [hI]
  exact h.fixed (t-k) t ((half_pos ha).trans_le ht₁) (sub_le_self _ hk₀.le)

open E6Dissipation

theorem Input.comparison (h : Input μ (jumps μ σ c) m U G)
    (hσ : σ ∈ Ioo (0:ℝ) 2) (hc : 0 < c) (hm : 0 < m) (hr : 0 < r)
    (hs : E6Jump.Step μ (jumps μ σ c) m r v g V) (ha : 0 < a) (hb : a ≤ b) :
    dist (U b) v - dist (U a) v ≤
      ∫ t in Ioc a b, (dist (U t) g - dist (U t) v)/r := by
  let F := fun n t => (dist (U t) g - phi m (ε n) v (U t))/r
  let D := fun t => (dist (U t) g+dist (U t) v)/r
  have hD : Continuous D :=
    ((h.time.dist continuous_const).add (h.time.dist continuous_const)).div_const _
  have hi : IntegrableOn D (Ioc a b) volume :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hb).mp (hD.intervalIntegrable _ _)
  have ht : Tendsto (fun n => ∫ t in Ioc a b, F n t) atTop
      (𝓝 (∫ t in Ioc a b, (dist (U t) g-dist (U t) v)/r)) := by
    apply tendsto_integral_of_dominated_convergence D (fun n =>
      (((h.time.dist continuous_const).sub
        ((phi_continuous hm (ε n) v).comp h.time)).div_const _).aestronglyMeasurable) hi
    · refine fun n => Eventually.of_forall fun t => ?_
      change ‖(dist (U t) g-phi m (ε n) v (U t))/r‖ ≤ D t
      rw [norm_div,Real.norm_of_nonneg hr.le]
      apply div_le_div_of_nonneg_right _ hr.le
      apply (norm_sub_le _ _).trans
      rw [Real.norm_of_nonneg dist_nonneg]
      exact add_le_add le_rfl (phi_bound hm _ _ _)
    exact Eventually.of_forall fun t =>
      ((phi_limit hm v (U t)).const_sub (dist (U t) g)).div_const r
  exact le_of_tendsto_of_tendsto ((phi_limit hm v (U b)).sub (phi_limit hm v (U a))) ht
    (Eventually.of_forall fun n => h.approximate hσ hc hm (ε_pos n) hr hs ha hb)

#print axioms Input.comparison

end Entropy

end NonLocalLib.Application.E6Continue
