module

public import NonLocalLib.Application.P19
public import NonLocalLib.Kernel.TrajectoryCompact
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
open Filter Topology Set MeasureTheory NonLocalLib.Kernel
open scoped RealInnerProductSpace ENNReal

namespace NonLocalLib.Application.P19Motion

-- claim: P19-t6-7@1
/-- Theorem 6.7, the weak-strong argument in (6.61)–(6.63).
In the weighted bond L² space, assume the strain converges weakly,
the tested difference quotients converge strongly, and the remainder
after linearization tends to zero. Pin the complete prefactor in c.
The tensor moment calculation, normalization and the linearization
estimate are separate, including the factor two in (6.61). -/
theorem weakStrong {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {x y : ℕ → H} {v w : H} {F : ℕ → ℝ} {M c : ℝ}
    (hb : ∀ n, ‖x n‖ ≤ M) (hx : ∀ z, Tendsto (fun n => ⟪x n,z⟫) atTop (𝓝 ⟪v,z⟫))
    (hy : Tendsto y atTop (𝓝 w))
    (hf : Tendsto (fun n => F n - c * ⟪x n,y n⟫) atTop (𝓝 0)) :
    Tendsto F atTop (𝓝 (c * ⟪v,w⟫)) := by
  have hlim : Tendsto (fun n => ⟪x n,y n - w⟫) atTop (𝓝 0) := by
    refine squeeze_zero_norm (a := fun n => M * ‖y n - w‖) ?_ ?_
    · exact fun n => (norm_inner_le_norm _ _).trans
        (mul_le_mul_of_nonneg_right (hb n) (norm_nonneg _))
    · simpa using (tendsto_iff_norm_sub_tendsto_zero.mp hy).const_mul M
  have h : Tendsto (fun n => ⟪x n,y n⟫) atTop (𝓝 ⟪v,w⟫) := by
    simpa only [inner_sub_right, sub_add_cancel, zero_add] using hlim.add (hx w)
  simpa only [sub_add_cancel, zero_add] using hf.add (h.const_mul c)
#print axioms weakStrong

-- claim: P19-t5-4@1
/-- Theorem 5.4, passage to (6.58) on a fixed tensor test supported
away from the process zone. The force includes the time test factor
and the load is independent of the horizon. Given the weak velocity
limit, the pointwise limit of the spatial pairing in Theorem 6.7 and
the uniform bound (6.56), obtain the limiting weak balance. The
spatial identification of the limiting stress is an input. -/
theorem testedBalance {ρ T C body I : ℝ} {M : ℕ → ℝ}
    {F : ℕ → ℝ → ℝ} {stress : ℝ → ℝ}
    (hm : Tendsto M atTop (𝓝 I))
    (hc : ∀ n, AEStronglyMeasurable (F n) (volume.restrict (Icc 0 T)))
    (hb : ∀ n, ∀ᵐ t ∂volume.restrict (Icc 0 T), ‖F n t‖ ≤ C)
    (hl : ∀ᵐ t ∂volume.restrict (Icc 0 T), Tendsto (fun n => F n t) atTop (𝓝 (stress t)))
    (he : ∀ n, ρ * M n - (∫ t in Icc 0 T, F n t) + body = 0) :
    ρ * I - (∫ t in Icc 0 T, stress t) + body = 0 := by
  have hf := tendsto_integral_of_dominated_convergence (fun _ => C) hc
    (integrableOn_const measure_Icc_lt_top.ne) hb hl
  apply tendsto_nhds_unique (((hm.const_mul ρ).sub hf).add_const body)
  exact tendsto_const_nhds.congr' (Eventually.of_forall fun n => (he n).symm)
#print axioms testedBalance

open NonLocalLib.Kernel.Trajectory
open scoped NNReal

-- claim: P19-t7-2@1
/-- Theorem 7.2, (7.12)–(7.14). Work with the L² displacement curves
on the compact time interval. Assuming the time Lipschitz and spatial
compactness estimates, a common energy cap and the subsequential
Griffith liminf, find one uniform limit and prove its Griffith bound
and SBV membership for every time. SBV is required on the finite
domain of G. No phase-field evolution is constructed here. -/
theorem sharpLimit {H : Type*} [MetricSpace H] [CompleteSpace H]
    {T : ℝ} {K : ℝ≥0} {M : ℝ≥0∞} (hM : M < ⊤)
    {u : ℕ → C(Icc (0:ℝ) T, H)} {P : ℕ → Icc (0:ℝ) T → ℝ≥0∞}
    {G : H → ℝ≥0∞} {SBV : Set H}
    (ht : ∀ n, LipschitzWith K (u n))
    (hp : ∀ t, IsCompact (closure (range (fun n => u n t))))
    (he : ∀ n t, P n t ≤ M)
    (hl : ∀ φ : ℕ → ℕ, StrictMono φ → ∀ t z, Tendsto (fun n => u (φ n) t) atTop (𝓝 z) →
      G z ≤ liminf (fun n => P (φ n) t) atTop)
    (hs : ∀ z, G z < ⊤ → z ∈ SBV) :
    ∃ v : C(Icc (0:ℝ) T, H), ∃ φ : ℕ → ℕ, StrictMono φ ∧
      TendstoUniformly (fun n t => u (φ n) t) v atTop ∧
      ∀ t, v t ∈ SBV ∧ G (v t) ≤ M := by
  obtain ⟨v,φ,hφ,hv⟩ := uniform_subsequence u K ht hp
  have hu := ContinuousMap.tendsto_iff_tendstoUniformly.mp hv
  refine ⟨v, φ, hφ, hu, fun t => ?_⟩
  have h : G (v t) ≤ M := by
    refine (hl φ hφ t _ (hu.tendsto_at t)).trans ?_
    have hle : ∀ᶠ n in atTop, P (φ n) t ≤ M := Eventually.of_forall fun n => he (φ n) t
    exact (liminf_le_liminf hle).trans_eq (liminf_const M)
  exact ⟨hs _ (h.trans_lt hM), h⟩
#print axioms sharpLimit

end NonLocalLib.Application.P19Motion
