module

public import NonLocalLib.Application.H4FifthTilt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Module

/-!
# Continuity and a spatially uniform initial singularity bound
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.H4.Fifth
open MeasureTheory Filter Topology Set Metric
open scoped ENNReal NNReal RealInnerProductSpace
open NonLocalLib.Kernel.InverseClock
open NonLocalLib.Application H6Laplace H6Generator H6Memory H6Slope H6Expectation
variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {U : Ω → ℝ → ℝ} {β a t : ℝ}
open Real
namespace Modes
variable {D : Type*} [TopologicalSpace D] {x : D → V} {μ : ℕ → ℝ}
    {f : ℕ → D → ℝ} {u : D → ℝ}

namespace Data

variable (h : Data μ f)

def rate (h : Data μ f) (P : Measure Ω) (U : Ω → ℝ → ℝ) (β : ℝ) (p : ℝ × D) :=
  total (slope P U β (orbit (heatFlow μ h.nonneg) (h.field p.2)) p.1)

theorem rate_cont (H : Stable P U β) {p : ℝ × D} (hp : 0 < p.1) :
    ContinuousAt (h.rate P U β) p := by
  let g := fun q : ℝ × D => (q.1^β,h.field q.2)
  let v := fun w : ℝ × V => tilt P U (orbit (heatFlow μ h.nonneg) w.2) w.1
  let a := fun q : ℝ × D => β*q.1^(β-1)
  have h₀ : ContinuousAt (fun q : ℝ × D => q.1) p := continuous_fst.continuousAt
  have h₁ : ContinuousAt a p := continuousAt_const.mul (h₀.rpow_const (Or.inl hp.ne'))
  have h₂ : ContinuousAt g p :=
    (h₀.rpow_const (Or.inl hp.ne')).prodMk (h.field_cont.comp continuous_snd).continuousAt
  have h₃ : Continuous v := tilt_joint H h.nonneg
  have h₄ : ContinuousAt (fun q => a q • v (g q)) p :=
    h₁.smul (h₃.continuousAt.comp h₂)
  exact (total.continuous.continuousAt.comp h₄)

theorem rate_bound [CompactSpace D] (H : Stable P U β) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ p : ℝ × D, 0 < p.1 → |h.rate P U β p| ≤ M*p.1^(β-1) := by
  obtain ⟨N,hn⟩ := isCompact_univ.exists_bound_of_continuousOn h.field_cont.continuousOn
  have hm := mean_nonneg H
  have hβ := H.order.1
  refine ⟨β * (mean P U * max 0 N),by positivity,fun p hp => ?_⟩
  refine (lp.norm_tsum_le (slope P U β (orbit (heatFlow μ h.nonneg)
    (h.field p.2)) p.1)).trans ?_
  rw [slope,norm_smul,Real.norm_of_nonneg (by positivity)]
  have h₁ := (tilt_norm H h.nonneg (h.field p.2) (p.1^β)).trans
    (mul_le_mul_of_nonneg_left ((hn _ (mem_univ _)).trans (le_max_right 0 N)) hm)
  exact (mul_le_mul_of_nonneg_left h₁ (by positivity)).trans_eq (by ring)

theorem rate_deriv (H : Stable P U β) (z : D) (ht : 0 < t) :
    HasDerivAt (fun s => h.solution P U (s,z)) (h.rate P U β (t,z)) t :=
  total.hasFDerivAt.comp_hasDerivAt t ((H.fractional (action h.nonneg)
    (h.graph_at z)).2.2.2.2 t ht).1

#print axioms rate_deriv

end Data
end Modes

end NonLocalLib.Application.H4.Fifth
