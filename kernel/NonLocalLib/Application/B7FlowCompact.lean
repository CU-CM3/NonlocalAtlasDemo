module

public import NonLocalLib.Application.B7FlowMoment
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# B7 · From (L) to square integrability of the full weighted increment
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


def LocalMoment (k : E × E → ℝ) :=
  ∀ K : Set E, IsCompact K →
    (∫⁻ x in K, ∫⁻ y, ENNReal.ofReal (moment k (x,y))) < ⊤

theorem strip (hm : Measurable k) (hk : ∀ z, 0 ≤ k z) (hL : LocalMoment k) : Strip k := by
  intro K hK
  let S : Set (E × E) := Prod.fst ⁻¹' K
  have hs : MeasurableSet S := measurable_fst hK.measurableSet
  have he : Measurable (moment k) := by unfold moment; fun_prop
  refine ⟨(he.indicator hs).aestronglyMeasurable,?_⟩
  rw [hasFiniteIntegral_iff_ofReal (Eventually.of_forall fun p =>
    indicator_nonneg (s := S) (fun z _ => moment_nonneg hk z) p)]
  have hh := hL K hK
  rw [← lintegral_indicator hK.measurableSet] at hh
  rw [lintegral_prod _ (he.indicator hs).ennreal_ofReal.aemeasurable]
  refine lt_of_eq_of_lt (lintegral_congr ?_) hh
  intro x
  by_cases h : x ∈ K <;> simp [S,h,indicator]

theorem finite_increment (hm : Measurable k) (hk : ∀ z, 0 ≤ k z)
    (hs : ∀ z, k (Prod.swap z) = k z) (hL : LocalMoment k)
    (hd : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ) :
    MemLp ((scalar Ω k a q).grad k φ) 2 ν := by
  obtain ⟨A,ha,he⟩ := increment_bound hd hc
  let F := (Prod.fst ⁻¹' tsupport φ).indicator (moment k)
  have hi : Integrable F ν := strip hm hk hL _ hc
  have hm' : Measurable ((scalar Ω k a q).grad k φ) := by
    unfold Data.grad
    simp only [increment]
    exact hm.sqrt.mul ((hd.continuous.measurable.comp measurable_fst).sub
      (hd.continuous.measurable.comp measurable_snd))
  rw [memLp_two_iff_integrable_sq hm'.aestronglyMeasurable]
  apply ((hi.add hi.swap).const_mul A).mono' (hm'.aestronglyMeasurable.pow 2)
  filter_upwards with z
  rw [Pi.pow_apply,Real.norm_of_nonneg (sq_nonneg _),Data.grad,increment,mul_pow,Real.sq_sqrt (hk z)]
  exact incident hk hs ha he z

end NonLocalLib.Application.B7.Flow
