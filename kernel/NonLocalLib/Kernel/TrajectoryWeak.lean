module

public import NonLocalLib.Kernel.Trajectory
public import Mathlib.MeasureTheory.Measure.SeparableMeasure
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.Analysis.InnerProductSpace.Dual
public import Mathlib.Analysis.Normed.Module.WeakDual
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Weak velocity limits of bounded-energy motions

A Hilbert-valued velocity is treated as a genuine Bochner L² class.
Testing its weak limit against time-dependent fields identifies the
distributional derivative. Test fields vanish at the two endpoints.
-/

@[expose] public section

noncomputable section

open Set Filter Topology MeasureTheory
open scoped RealInnerProductSpace

namespace NonLocalLib.Kernel.Trajectory

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

abbrev time (T : ℝ) := volume.restrict (Icc (0 : ℝ) T)
abbrev Path (T : ℝ) (H : Type*) [NormedAddCommGroup H] := Lp H 2 (time T)

variable {T : ℝ} {u v : ℝ → H}

omit [InnerProductSpace ℝ H] in
theorem path_mem (hu : ContinuousOn u (Icc 0 T)) : MemLp u 2 (time T) := by
  obtain ⟨C, hc⟩ := isCompact_Icc.exists_bound_of_continuousOn hu
  exact MemLp.of_bound (hu.aestronglyMeasurable_of_isCompact isCompact_Icc measurableSet_Icc)
    C ((ae_restrict_mem measurableSet_Icc).mono hc)

def sample (hu : ContinuousOn u (Icc 0 T)) : Path T H := (path_mem hu).toLp u

theorem pairing (hu : ContinuousOn u (Icc 0 T)) (hv : ContinuousOn v (Icc 0 T)) :
    ⟪sample hu, sample hv⟫ = ∫ t in Icc (0 : ℝ) T, ⟪u t, v t⟫ := by
  rw [L2.inner_def]
  apply integral_congr_ae
  unfold sample
  filter_upwards [(path_mem hu).coeFn_toLp, (path_mem hv).coeFn_toLp] with t ht hs
  rw [ht, hs]

variable [CompleteSpace H] [TopologicalSpace.SeparableSpace H]

/-- Sequential Banach–Alaoglu followed by real Hilbert space duality. -/
theorem weak_subsequence (v : ℕ → H) {C : ℝ} (hc : ∀ n, ‖v n‖ ≤ C) :
    ∃ (w : H) (φ : ℕ → ℕ), StrictMono φ ∧ ‖w‖ ≤ C ∧
      ∀ y : H, Tendsto (fun n => ⟪v (φ n), y⟫) atTop (𝓝 ⟪w, y⟫) := by
  let R := InnerProductSpace.toDual ℝ H
  let z := fun n => StrongDual.toWeakDual (R (v n))
  have hz (n : ℕ) : z n ∈ WeakDual.toStrongDual ⁻¹' Metric.closedBall (0 : StrongDual ℝ H) C := by
    rw [Set.mem_preimage, Metric.mem_closedBall, dist_zero_right]
    exact (R.norm_map (v n)).trans_le (hc n)
  obtain ⟨w, hw, φ, hφ, ht⟩ := WeakDual.isSeqCompact_closedBall ℝ H 0 C hz
  rw [Set.mem_preimage, Metric.mem_closedBall, dist_zero_right] at hw
  refine ⟨R.symm w.toStrongDual, φ, hφ, (R.symm.norm_map _).trans_le hw, fun y => ?_⟩
  rw [show ⟪R.symm w.toStrongDual, y⟫ = w y from InnerProductSpace.toDual_symm_apply]
  exact (WeakDual.continuous_eval continuous_id y).continuousAt.tendsto.comp ht

variable {ρ C : ℝ} {b : ℝ → H} {p : ℕ → H → ℝ}
    {x w y q : ℕ → ℝ → H}

omit [CompleteSpace H] [TopologicalSpace.SeparableSpace H] in
theorem motion_continuous {P : H → ℝ} {a g : ℝ → H} (m : Motion ρ T b P u v a g) :
    ContinuousOn u (Icc 0 T) ∧ ContinuousOn v (Icc 0 T) :=
  ⟨fun t h => (m.velocity t h).continuousWithinAt,
    fun t h => (m.acceleration t h).continuousWithinAt⟩

/-- Uniform mechanical energy bounds the full sequence in L² in time. -/
theorem velocities (hρ : 0 < ρ)
    (hm : ∀ i, Motion ρ T b (p i) (x i) (w i) (y i) (q i))
    (he : ∀ i, ∀ t ∈ Icc 0 T, total ρ (p i) (x i) (w i) t ≤ C) :
    ∃ (z : Path T H) (φ : ℕ → ℕ), StrictMono φ ∧ ∀ f : Path T H,
      Tendsto (fun n => ⟪sample (motion_continuous (hm (φ n))).2, f⟫)
        atTop (𝓝 ⟪z, f⟫) := by
  let K := √(2 * C / ρ)
  let V : ℕ → Path T H := fun i => sample (motion_continuous (hm i)).2
  have hbound (i : ℕ) : ‖V i‖ ≤ measureUnivNNReal (time T) ^ ((2 : ENNReal).toReal⁻¹) * K := by
    refine Lp.norm_le_of_ae_bound (Real.sqrt_nonneg _) ?_
    filter_upwards [ae_restrict_mem (μ := volume) (s := Icc (0 : ℝ) T) measurableSet_Icc,
      (path_mem (motion_continuous (hm i)).2).coeFn_toLp] with t ht hv
    change ‖((path_mem (motion_continuous (hm i)).2).toLp (w i)) t‖ ≤ K
    rw [hv]
    apply Real.le_sqrt_of_sq_le
    rw [le_div_iff₀ hρ]
    have h := he i t ht
    unfold total at h
    linarith [(hm i).nonneg t ht]
  have : Fact ((2 : ENNReal) ≠ ⊤) := ⟨ENNReal.ofNat_ne_top⟩
  have : SecondCountableTopology (Path T H) := inferInstance
  obtain ⟨z, φ, hφ, _, hz⟩ := weak_subsequence V hbound
  exact ⟨z, φ, hφ, hz⟩

omit [CompleteSpace H] [TopologicalSpace.SeparableSpace H] in
theorem time_parts (hT : 0 ≤ T) {P : H → ℝ} {a g ψ dψ : ℝ → H}
    (m : Motion ρ T b P u v a g) (hd : ContinuousOn dψ (Icc 0 T))
    (hψ : ∀ t ∈ Icc 0 T, HasDerivWithinAt ψ (dψ t) (Icc 0 T) t)
    (h₀ : ψ 0 = 0) (h₁ : ψ T = 0) :
    (∫ t in Icc (0 : ℝ) T, ⟪v t, ψ t⟫) = -(∫ t in Icc (0 : ℝ) T, ⟪u t, dψ t⟫) := by
  have hc : ContinuousOn ψ (Icc 0 T) := fun t ht => (hψ t ht).continuousWithinAt
  obtain ⟨hu, hv⟩ := motion_continuous m
  have de (t : ℝ) (ht : t ∈ Icc 0 T) :
      HasDerivWithinAt (fun s => ⟪u s, ψ s⟫) (⟪u t, dψ t⟫ + ⟪v t, ψ t⟫) (Icc 0 T) t :=
    (m.velocity t ht).inner ℝ (hψ t ht)
  have hi : (∫ t in (0 : ℝ)..T, ⟪u t, dψ t⟫ + ⟪v t, ψ t⟫) =
      ⟪u T, ψ T⟫ - ⟪u 0, ψ 0⟫ := by
    have hf : ContinuousOn (fun s => ⟪u s, ψ s⟫) (Icc 0 T) := hu.inner hc
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hT hf ?_ ?_
    · exact fun t ht => (de t (Ioo_subset_Icc_self ht)).hasDerivAt (Icc_mem_nhds ht.1 ht.2)
    · apply ContinuousOn.intervalIntegrable
      rw [uIcc_of_le hT]
      exact (hu.inner hd).add (hv.inner hc)
  rw [intervalIntegral.integral_of_le hT, ← integral_Icc_eq_integral_Ioc,
    integral_add ((hu.inner hd).integrableOn_Icc) ((hv.inner hc).integrableOn_Icc),
    h₁, h₀, inner_zero_right, inner_zero_right, sub_zero] at hi
  linarith

/-- Every weak velocity limit obtained from these trajectories is the
weak time derivative of their pointwise displacement limit. -/
theorem derivative_limit (hρ : 0 < ρ) (hT : 0 ≤ T)
    (hm : ∀ i, Motion ρ T b (p i) (x i) (w i) (y i) (q i))
    (he : ∀ i, ∀ t ∈ Icc 0 T, total ρ (p i) (x i) (w i) t ≤ C)
    {x₀ : H} (h₀ : ∀ n, x n 0 = x₀)
    (hu : ∀ t ∈ Icc 0 T, Tendsto (fun n => x n t) atTop (𝓝 (u t))) :
    ∃ (z : Path T H) (φ : ℕ → ℕ), StrictMono φ ∧
      (∀ f : Path T H, Tendsto (fun n => ⟪sample (motion_continuous (hm (φ n))).2, f⟫)
        atTop (𝓝 ⟪z, f⟫)) ∧
      ∀ ψ dψ : ℝ → H, ContinuousOn dψ (Icc 0 T) →
        (∀ t ∈ Icc 0 T, HasDerivWithinAt ψ (dψ t) (Icc 0 T) t) → ψ 0 = 0 → ψ T = 0 →
        (∫ t in Icc (0 : ℝ) T, ⟪z t, ψ t⟫) = -(∫ t in Icc (0 : ℝ) T, ⟪u t, dψ t⟫) := by
  obtain ⟨z, φ, hφ, hz⟩ := velocities hρ hm he
  refine ⟨z, φ, hφ, hz, ?_⟩
  intro ψ dψ hd hψ hz₀ hz₁
  have hc : ContinuousOn ψ (Icc 0 T) := fun t ht => (hψ t ht).continuousWithinAt
  have ht : ⟪z, sample hc⟫ = ∫ t in Icc (0 : ℝ) T, ⟪z t, ψ t⟫ := by
    rw [L2.inner_def]
    apply integral_congr_ae
    unfold sample
    filter_upwards [(path_mem hc).coeFn_toLp] with t h
    rw [h]
  let K := ‖x₀‖ + √(2 * C / ρ) * T
  have hx (n : ℕ) (t : ℝ) (h : t ∈ Icc 0 T) : ‖x n t‖ ≤ K := by
    have h' := (hm n).time_bound hρ (he n) (show (0 : ℝ) ∈ Icc 0 T from ⟨le_rfl, hT⟩) h
    rw [h₀, sub_zero, abs_of_nonneg h.1] at h'
    have h'' := (norm_sub_norm_le (x n t) x₀).trans
      (h'.trans (mul_le_mul_of_nonneg_left h.2 (Real.sqrt_nonneg _)))
    unfold K
    linarith
  have hi : Tendsto (fun n => ∫ t in Icc (0 : ℝ) T, ⟪x (φ n) t, dψ t⟫) atTop
      (𝓝 (∫ t in Icc (0 : ℝ) T, ⟪u t, dψ t⟫)) := by
    refine tendsto_integral_of_dominated_convergence (fun t => K * ‖dψ t‖) ?_
      (hd.norm.integrableOn_Icc.const_mul _) ?_ ?_
    · intro n
      exact ((motion_continuous (hm (φ n))).1.inner hd).aestronglyMeasurable_of_isCompact
        isCompact_Icc measurableSet_Icc
    · intro n
      filter_upwards [ae_restrict_mem measurableSet_Icc] with t h
      exact (norm_inner_le_norm _ _).trans
        (mul_le_mul_of_nonneg_right (hx _ t h) (norm_nonneg _))
    · filter_upwards [ae_restrict_mem measurableSet_Icc] with t h
      exact ((hu t h).comp hφ.tendsto_atTop).inner tendsto_const_nhds
  rw [← ht]
  refine tendsto_nhds_unique_of_eventuallyEq (hz (sample hc)) hi.neg ?_
  filter_upwards with n
  rw [pairing]
  exact time_parts hT (hm (φ n)) hd hψ hz₀ hz₁

end NonLocalLib.Kernel.Trajectory
