module

public import NonLocalLib.Application.B7FlowUniform
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# B7 · Integrability of both terms in the split form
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


theorem Coefficient.pair_integrable (b : Coefficient E) (t : ℝ) (u v : Y)
    {G : E × E → ℝ} (h : (fun z => ⟪u z,v z⟫) =ᵐ[ν] G) :
    Integrable (fun z => b.w t z * G z) ν := by
  refine (L2.integrable_inner (𝕜 := ℝ) (b.mult t u) v).congr ?_
  filter_upwards [b.mult_ae t u,h] with z hz he
  rw [hz,← he,Real.inner_apply,Real.inner_apply,mul_assoc]

def split (b : Coefficient E) (d : Data E ℝ) (t : ℝ) (u v : d.space) (z : E × E) :=
  (1/2:ℝ) * (b.w t z * elastic d (d.state u) (d.state v) z) +
    b.w t z * skew d (d.state u) (d.state v) z

theorem split_integral (b : Coefficient E) (h : Comparison d C D) (hk : ∀ z, 0 ≤ d.k z)
    (t : ℝ) (u v : d.space) :
    Integrable (split b d t u v) ν ∧ (∫ z, split b d t u v z ∂ν) = energy b d t u v := by
  have hs := b.pair_integrable t _ _ (elastic_eq hk u v)
  have ha := b.pair_integrable t _ _ (skew_eq h u v)
  refine ⟨(hs.const_mul _).add ha,?_⟩
  unfold split
  rw [integral_add (hs.const_mul _) ha,integral_const_mul]
  rfl

theorem Coefficient.weighted_integral (b : Coefficient E) (u v : Y)
    {G : E × E → ℝ} (h : (fun z => ⟪u z,v z⟫) =ᵐ[ν] G) :
    Measurable (fun t => ∫ z, b.w t z * G z ∂ν) := by
  have hh : StronglyMeasurable (fun t => b.mult t u) :=
    b.strong stronglyMeasurable_const
  have ht : Measurable (fun t => ⟪b.mult t u,v⟫) :=
    (hh.inner (𝕜 := ℝ) stronglyMeasurable_const).measurable
  simpa only [b.pair _ _ _ h] using ht

end NonLocalLib.Application.B7.Flow
