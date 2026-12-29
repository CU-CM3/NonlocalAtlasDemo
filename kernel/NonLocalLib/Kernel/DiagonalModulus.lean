module
public import NonLocalLib.Kernel.TestedVelocity
public import NonLocalLib.Kernel.TrajectoryCompact
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# From an initial diagonal limit to a uniform modulus
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Kernel.Trajectory
open MeasureTheory Filter Topology Set Metric
open scoped ENNReal NNReal RealInnerProductSpace
variable {H : Type*} [NormedAddCommGroup H]
    {T : ℝ} {w : ℕ → ℝ → H} {v₀ : H}

/-- Uniformity at the endpoint reduces to diagonal convergence as the
index escapes all finite sets. Continuity for each fixed index handles
the discarded prefix. -/
theorem diagonal_modulus (hv : ∀ n, w n 0 = v₀)
    (hc : ∀ n, ContinuousWithinAt (w n) (Icc 0 T) 0)
    (h : ∀ (j : ℕ → ℕ) (τ : ℕ → ℝ), Tendsto j atTop atTop →
      (∀ n, τ n ∈ Icc 0 T) → Tendsto τ atTop (𝓝 0) →
      Tendsto (fun n => w (j n) (τ n)) atTop (𝓝 v₀)) :
    ∀ c : ℝ, 0 < c → ∃ δ : ℝ, 0 < δ ∧
      ∀ n s, s ∈ Icc 0 T → s < δ → ‖w n s - v₀‖ ≤ c := by
  intro c hc'
  by_contra! hbad
  choose j τ hm hd hb using fun n : ℕ =>
    hbad (1 / ((n:ℝ)+1)) (by positivity)
  have ht : Tendsto τ atTop (𝓝 0) := squeeze_zero (fun n => (hm n).1)
    (fun n => (hd n).le) tendsto_one_div_add_atTop_nhds_zero_nat
  have htw : Tendsto τ atTop (𝓝[Icc 0 T] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨ht,.of_forall hm⟩
  have hj : Tendsto j atTop atTop := by
    apply Filter.tendsto_atTop.2
    intro L
    have hl (k : ℕ) : ∀ᶠ n in atTop, ‖w k (τ n) - v₀‖ < c := by
      have hh := (hc k).tendsto.comp htw
      rw [hv k] at hh
      simpa only [Function.comp_apply,dist_eq_norm] using Metric.tendsto_nhds.mp hh c hc'
    filter_upwards [(eventually_all_finite (finite_Iio L)).mpr (fun k _ => hl k)] with n hn
    exact le_of_not_gt fun hn' => (hb n).not_ge (hn (j n) hn').le
  obtain ⟨n,hn⟩ := (Metric.tendsto_nhds.mp (h j τ hj hm ht) c hc').exists
  rw [dist_eq_norm] at hn
  exact (hb n).not_ge hn.le

#print axioms diagonal_modulus

end NonLocalLib.Kernel.Trajectory
