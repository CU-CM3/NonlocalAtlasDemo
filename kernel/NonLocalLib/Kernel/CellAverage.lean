module

public import Mathlib.Analysis.Convex.Integral
public import Mathlib.Analysis.Convex.SpecificFunctions.Basic
public import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.GCongr

/-! # Jensen on a transport cell including zero-mass cells -/

@[expose] public section
noncomputable section
namespace NonLocalLib.Kernel.CellAverage
open MeasureTheory Set Filter Topology

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsFiniteMeasure μ]
    {T : X → X} {p : ℕ} {u : X → ℝ} {S : Finset X}

/-- Cellwise comparison, valid at all integer powers p ≥ 1. -/
theorem power (hp : 1 ≤ p) (hu : MemLp u p μ) (c : ℝ) :
    (∫ _ : X, ‖(⨍ x, u x ∂μ) - c‖^p ∂μ) ≤ (∫ x, ‖u x-c‖^p ∂μ) := by
  by_cases hz : μ = 0
  · simp [hz]
  let _ : NeZero μ := ⟨hz⟩
  have h₁ : Integrable u μ := hu.integrable (by exact_mod_cast hp)
  have h₂ : MemLp (fun _ : X => c) p μ := memLp_const c
  have hc : ConvexOn ℝ (univ : Set ℝ) (fun y => ‖y‖^p) := by
    simpa only [Pi.pow_def] using
      (convexOn_norm (convex_univ (𝕜 := ℝ) (E := ℝ))).pow (fun y _ => norm_nonneg y) p
  have h := hc.map_average_le (by fun_prop) isClosed_univ
    (Eventually.of_forall fun _ => mem_univ _) (h₁.sub (integrable_const c))
    (hu.sub h₂).integrable_norm_pow'
  rw [average_sub h₁ (integrable_const c),average_const] at h
  simp only [Pi.sub_apply] at h
  have hm : 0 < μ.real univ := by
    rw [measureReal_def]
    exact ENNReal.toReal_pos (by simp [hz]) (measure_ne_top _ _)
  rw [average_eq (f := fun x => ‖u x-c‖^p),smul_eq_mul] at h
  rw [integral_const,smul_eq_mul]
  exact (le_inv_mul_iff₀ hm).mp h

variable [MeasurableSingletonClass X]

def cell (T : X → X) (a : X) := {x | T x = a}

theorem measurable_cell (hT : Measurable T) (a : X) :
    MeasurableSet (cell T a) := hT (measurableSet_singleton a)

def sample (μ : Measure X) (S : Finset X) (T : X → X) (u : X → ℝ) (a : X) :=
  ∑ b ∈ S, ({b} : Set X).indicator (fun _ => ⨍ x in cell T b, u x ∂μ) a

omit [IsFiniteMeasure μ] in
theorem sample_mem (ν : Measure X) [IsFiniteMeasure ν] (p : ℕ) (u : X → ℝ)
    (S : Finset X) (T : X → X) : MemLp (sample μ S T u) p ν := by
  unfold sample
  apply memLp_finsetSum S
  exact fun a _ => (memLp_const _).indicator (measurableSet_singleton a).nullMeasurableSet

omit [IsFiniteMeasure μ] [MeasurableSingletonClass X] in
theorem sample_value {a : X} (ha : a ∈ S) :
    sample μ S T u a = ⨍ x in cell T a, u x ∂μ := by
  classical
  simp [sample,Set.indicator,ha]

#print axioms power
#print axioms sample_mem
#print axioms sample_value
end NonLocalLib.Kernel.CellAverage
