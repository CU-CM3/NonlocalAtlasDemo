module

public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Function.LpSeminorm.Indicator
public import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Tactic.Linarith

/-!
# Kinetic lower bounds from weak L² convergence

Weak convergence in time need not give weak convergence at individual
times. Restricting the test field to measurable regions gives a useful
pointwise bound by the upper limit of the kinetic energies.
-/

public section

open Set MeasureTheory Filter Topology
open scoped RealInnerProductSpace

namespace NonLocalLib.Kernel.WeakKinetic

variable {X H : Type*} [MeasurableSpace X] [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {μ : Measure X} {v : ℕ → Lp H 2 μ} {z : Lp H 2 μ}

theorem localized (h : ∀ f : Lp H 2 μ,
    Tendsto (fun n => ⟪v n, f⟫) atTop (𝓝 ⟪z, f⟫)) {S : Set X} (hs : MeasurableSet S) :
    Tendsto (fun n => ∫ x in S, ⟪v n x, z x⟫ ∂μ) atTop
      (𝓝 (∫ x in S, ‖z x‖ ^ 2 ∂μ)) := by
  have hi := (Lp.memLp z).indicator hs.nullMeasurableSet
  let f := hi.toLp _
  have he (w : Lp H 2 μ) : ⟪w, f⟫ = ∫ x in S, ⟪w x, z x⟫ ∂μ := by
    rw [L2.inner_def, ← integral_indicator hs]
    apply integral_congr_ae
    unfold f
    filter_upwards [hi.coeFn_toLp] with x hx
    rw [hx]
    by_cases hS : x ∈ S <;> simp [hS]
  have ht := h f
  simpa only [he, real_inner_self_eq_norm_sq] using ht

variable [IsFiniteMeasure μ]

theorem tail_bound (h : ∀ f : Lp H 2 μ,
    Tendsto (fun n => ⟪v n, f⟫) atTop (𝓝 ⟪z, f⟫)) (c : ℝ) (N : ℕ) :
    ∀ᵐ x ∂μ, (∀ n ≥ N, ‖v n x‖ ^ 2 ≤ c) → ‖z x‖ ^ 2 ≤ c := by
  let S := {x | c < ‖z x‖ ^ 2} ∩ ⋂ n : ℕ, {x | ‖v (N + n) x‖ ^ 2 ≤ c}
  have hs : MeasurableSet S :=
    (measurableSet_lt measurable_const ((Lp.stronglyMeasurable z).norm.measurable.pow_const 2)).inter
      (MeasurableSet.iInter fun n => measurableSet_le
        ((Lp.stronglyMeasurable (v (N + n))).norm.measurable.pow_const 2) measurable_const)
  have hi : Integrable (fun x => ‖z x‖ ^ 2) (μ.restrict S) :=
    ((memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable z)).mp (Lp.memLp z)).integrableOn
  have hc : Integrable (fun _ : X => c) (μ.restrict S) := integrable_const _
  have hb : (∫ x in S, ‖z x‖ ^ 2 ∂μ) ≤ ∫ x in S, (‖z x‖ ^ 2 + c) / 2 ∂μ := by
    apply le_of_tendsto (localized h hs)
    filter_upwards [eventually_ge_atTop N] with n hn
    obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le hn
    refine integral_mono_ae (L2.integrable_inner (𝕜 := ℝ) (v (N + i)) z).integrableOn
      ((hi.add hc).div_const _) ?_
    filter_upwards [ae_restrict_mem hs] with x hx
    have hle : ‖v (N + i) x‖ ^ 2 ≤ c := mem_iInter.mp hx.2 i
    have hp := (le_abs_self _).trans (abs_real_inner_le_norm (v (N + i) x) (z x))
    nlinarith [sq_nonneg (‖v (N + i) x‖ - ‖z x‖)]
  rw [integral_div, integral_add hi hc] at hb
  have hn : 0 ≤ᵐ[μ.restrict S] (fun x => ‖z x‖ ^ 2 - c) := by
    filter_upwards [ae_restrict_mem hs] with x hx
    exact sub_nonneg.mpr (show c < ‖z x‖ ^ 2 from hx.1).le
  have he : (fun x => ‖z x‖ ^ 2 - c) =ᵐ[μ.restrict S] 0 := by
    apply (integral_eq_zero_iff_of_nonneg_ae hn (hi.sub hc)).mp
    refine le_antisymm ?_ (integral_nonneg_of_ae hn)
    rw [integral_sub hi hc]
    linarith
  rw [EventuallyEq, ae_restrict_iff' hs] at he
  filter_upwards [he] with x hx
  intro hv
  by_contra! hz
  have hxS : x ∈ S := ⟨hz, mem_iInter.mpr fun i => hv _ (Nat.le_add_right _ _)⟩
  exact hz.ne (sub_eq_zero.mp (hx hxS)).symm

/-- Every strictly smaller energy threshold is crossed infinitely
often at almost every point. -/
theorem frequent (h : ∀ f : Lp H 2 μ,
    Tendsto (fun n => ⟪v n, f⟫) atTop (𝓝 ⟪z, f⟫)) :
    ∀ᵐ x ∂μ, ∀ c : ℝ, c < ‖z x‖ ^ 2 → ∃ᶠ n in atTop, c < ‖v n x‖ ^ 2 := by
  filter_upwards [ae_all_iff.mpr (fun q : ℚ => ae_all_iff.mpr (tail_bound h q))] with x hx
  intro c hc
  obtain ⟨q, hq, hq'⟩ := exists_rat_btwn hc
  by_contra hn
  obtain ⟨N, hN⟩ := eventually_atTop.mp (not_frequently.mp hn)
  exact hq'.not_ge (hx q N fun n h => (le_of_not_gt (hN n h)).trans hq.le)

end NonLocalLib.Kernel.WeakKinetic
