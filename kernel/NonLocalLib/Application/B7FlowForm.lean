module

public import NonLocalLib.Application.B7FlowPaired
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# B7 · Actual time form, measurability and symmetric truncations
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.B7.Flow
open MeasureTheory Filter Topology Set Metric
open Real
open scoped ENNReal NNReal Classical BigOperators

open scoped RealInnerProductSpace
open ContinuousLinearMap

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

local notation "ν" => Measure.prod (volume : Measure E) (volume : Measure E)
local notation "X" => Lp ℝ 2 (volume : Measure E)
local notation "Y" => Lp ℝ 2 (Measure.prod (volume : Measure E) (volume : Measure E))

open C7Graph C7Comparison C7Forms
variable {d : Data E ℝ} {C D : ℝ}

open B7Cancellation
open scoped ContDiff

variable {Ω : Set E} {k a q : E × E → ℝ} {φ : E → ℝ}

variable {s r p : E × E → ℝ≥0∞}

def Ek (b : Coefficient E) (Ω : Set E) (p r : E × E → ℝ≥0∞) (t : ℝ)
    (u v : (data Ω p r).space) :=
  ∫ z, paired b Ω p r t u v z ∂ν

def apart (n : ℕ) := {z : E × E | tiny n < ‖z.1-z.2‖}

namespace Inputs
variable (H : Inputs p r C D) (b : Coefficient E)
include H

theorem exact_form (t : ℝ) (u v : (data Ω p r).space) :
    ⟪(family b (H.comparison Ω)).op t u,v⟫ = Ek b Ω p r t u v :=
  (spatial_energy b (H.comparison Ω) (fun _ => ENNReal.toReal_nonneg) t u v).trans
    (H.integral b t u v).2.symm

theorem measurable (u v : (data Ω p r).space) :
    Measurable (fun t => Ek b Ω p r t u v) := by
  have hg : StronglyMeasurable (fun t => (family b (H.comparison Ω)).op t u) :=
    (family b (H.comparison Ω)).meas (fun _ => u) stronglyMeasurable_const
  have ht : Measurable (fun t => ⟪(family b (H.comparison Ω)).op t u,v⟫) :=
    (hg.inner (𝕜 := ℝ) stronglyMeasurable_const).measurable
  simpa only [H.exact_form b] using ht

theorem cutoff_limit (t : ℝ) (u v : (data Ω p r).space) :
    Tendsto (fun n => ∫ z in apart n, paired b Ω p r t u v z ∂ν)
      atTop (𝓝 (Ek b Ω p r t u v)) := by
  let F := paired b Ω p r t u v
  have h₁ : ∀ n, MeasurableSet (apart (E := E) n) :=
    fun n => measurableSet_lt measurable_const (by fun_prop)
  have h₂ : Monotone (apart (E := E)) := by
    intro i j hij z hz
    exact lt_of_le_of_lt (one_div_le_one_div_of_le (by positivity)
      (add_le_add_left (Nat.cast_le.mpr hij) (1:ℝ))) hz
  have ht := tendsto_setIntegral_of_monotone h₁ h₂ (H.integral b t u v).1.integrableOn
  have he : (⋃ n, apart n).indicator F = F := by
    funext z
    by_cases hh : z.1 = z.2
    · by_cases h : z ∈ ⋃ n, apart n
      · exact indicator_of_mem h _
      rw [indicator_of_notMem h]
      simp [F,paired,term,hh]
    have hp := norm_pos_iff.mpr (sub_ne_zero.mpr hh)
    obtain ⟨n,hn⟩ := (tiny_tends.eventually (gt_mem_nhds hp)).exists
    exact indicator_of_mem (mem_iUnion.mpr ⟨n,hn⟩) _
  change Tendsto _ _ (𝓝 (∫ z in ⋃ n, apart n, F z ∂ν)) at ht
  rw [← integral_indicator (MeasurableSet.iUnion h₁),he] at ht
  exact ht

end Inputs

end NonLocalLib.Application.B7.Flow
