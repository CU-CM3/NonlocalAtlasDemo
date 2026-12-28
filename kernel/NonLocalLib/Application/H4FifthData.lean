module

public import NonLocalLib.Application.H4FifthFamily
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Module

/-!
# Bounded joint continuity and both Dirichlet traces from the original series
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

def solution (h : Data μ f) (P : Measure Ω) (U : Ω → ℝ → ℝ) (p : ℝ × D) :=
  total (avg P U μ h.nonneg (p.1,h.value p.2))

def applied (h : Data μ f) (P : Measure Ω) (U : Ω → ℝ → ℝ) (p : ℝ × D) :=
  total (avg P U μ h.nonneg (p.1,h.field p.2))

theorem state_sum (H : Stable P U β) (p : ℝ × D) :
    HasSum (fun n => relax P U (μ n) p.1 * f n p.2) (h.solution P U p) :=
  summed H h.nonneg (h.value p.2) p.1

theorem field_sum (H : Stable P U β) (p : ℝ × D) :
    HasSum (fun n => -μ n * (relax P U (μ n) p.1 * f n p.2)) (h.applied P U p) := by
  have hh := summed H h.nonneg (h.field p.2) p.1
  exact hh.congr_fun (fun n => mul_left_comm _ _ _)

theorem state_cont (H : Stable P U β) : Continuous (h.solution P U) :=
  total.continuous.comp ((avg_cont H h.nonneg).comp
    (continuous_fst.prodMk (h.value_cont.comp continuous_snd)))

theorem applied_cont (H : Stable P U β) : Continuous (h.applied P U) :=
  total.continuous.comp ((avg_cont H h.nonneg).comp
    (continuous_fst.prodMk (h.field_cont.comp continuous_snd)))

theorem initial (H : Stable P U β) (z : D) :
    h.solution P U (0,z) = ∑' n, f n z ∧ h.applied P U (0,z) = ∑' n, -μ n * f n z := by
  rw [solution,applied,avg_initial H,avg_initial H]
  exact ⟨rfl,rfl⟩

theorem trace (H : Stable P U β) {z : D} (hz : ∀ n, f n z = 0) (t : ℝ) :
    h.solution P U (t,z) = 0 ∧ h.applied P U (t,z) = 0 := by
  have hv : h.value z = 0 := lp.ext (funext hz)
  have hf : h.field z = 0 := lp.ext (funext fun n => by
    change -μ n * f n z = 0
    rw [hz n,mul_zero])
  simp only [solution,applied,hv,hf,avg_zero H,map_zero,and_self]

theorem bounded [CompactSpace D] (H : Stable P U β) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ p, |h.solution P U p| ≤ M ∧ |h.applied P U p| ≤ M := by
  obtain ⟨M,hm⟩ := isCompact_univ.exists_bound_of_continuousOn h.value_cont.continuousOn
  obtain ⟨N,hn⟩ := isCompact_univ.exists_bound_of_continuousOn h.field_cont.continuousOn
  refine ⟨max 0 (max M N),le_max_left _ _,fun p => ⟨?_,?_⟩⟩
  · exact (lp.norm_tsum_le _).trans ((avg_norm H h.nonneg (p.1,h.value p.2)).trans
      ((hm _ (mem_univ _)).trans ((le_max_left _ _).trans (le_max_right _ _))))
  exact (lp.norm_tsum_le _).trans ((avg_norm H h.nonneg (p.1,h.field p.2)).trans
    ((hn _ (mem_univ _)).trans ((le_max_right _ _).trans (le_max_right _ _))))

#print axioms bounded

end Data
end Modes

end NonLocalLib.Application.H4.Fifth
