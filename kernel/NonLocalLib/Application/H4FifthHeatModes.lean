module

public import NonLocalLib.Application.H4FifthHeatDomain
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Module

/-!
# From ordinary killed eigenmodes to the full deterministic series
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
open Real Modes
namespace Unique
variable {D : Type*} [TopologicalSpace D] [MeasurableSpace D] [BorelSpace D] [CompactSpace D]
    {ν : Measure D} [IsFiniteMeasure ν]
    {B : HilbertBasis ℕ ℝ (Lp ℝ 2 ν)} {φ : ℕ → C(D,ℝ)}
    {u v d e : ℝ × D → ℝ} {β t : ℝ} {μ : ℕ → ℝ} {f : ℕ → D → ℝ}
variable {g : C(D,ℝ)}
variable {T : ℝ → Lp ℝ 2 ν →L[ℝ] Lp ℝ 2 ν} {y : C(D,ℝ)}
variable [SecondCountableTopology D] [ν.IsOpenPosMeasure]
    {Ξ W : Type*} [MeasurableSpace Ξ] [MeasurableSpace W]
    {R : Measure Ξ} [IsProbabilityMeasure R] {Q : Measure W} [IsProbabilityMeasure Q]
    {X : Ξ × ℝ → D} {τ : Ξ → ℝ} {Y : W → ℝ} {z : D}

namespace Input

variable (h : Input B φ μ g y)

theorem initial_total (z : D) : total (h.data.value z) = g z := by
  let x : C(D,ℝ) := ⟨fun w => total (h.data.value w),total.continuous.comp h.data.value_cont⟩
  have he : x = g := by
    apply complete B
    intro n
    exact h.modes.series_test n h.data.value_cont (g:=x) (fun _ => rfl)
      (c:=fun n => coefficient B n g) (fun _ _ => rfl)
  exact DFunLike.congr_fun he z

include h

-- claim: H4-t3-6@1
/-- Testing the ordinary killed motion on individual eigenfunctions
suffices to recover the deterministic expansion for g. The integral
is taken in ℓ¹ before projecting onto the individual coordinates. -/
theorem heat_of_modes (hx : Measurable X) (hτ : Measurable τ)
    (he : ∀ s > 0, ∀ n, heat R X τ (φ n) s = exp (-μ n*s) * φ n z) :
    Data.HeatExpansion μ (contribution B φ g) z R X τ g := by
  intro s hs
  let F := fun ω => if s < τ ω then h.data.value (X (ω,s)) else (0:V)
  have hm : StronglyMeasurable F := StronglyMeasurable.ite
    (measurableSet_lt measurable_const hτ)
    (h.data.value_cont.stronglyMeasurable.comp_measurable
      (hx.comp (measurable_id.prodMk measurable_const))) stronglyMeasurable_const
  obtain ⟨M,hM⟩ := isCompact_univ.exists_bound_of_continuousOn h.data.value_cont.continuousOn
  have hi : Integrable F R := by
    apply (integrable_const (max M 0)).mono' hm.aestronglyMeasurable
    filter_upwards with ω
    dsimp only [F]
    split
    · exact (hM _ (mem_univ _)).trans (le_max_left _ _)
    rw [norm_zero]
    exact le_max_right _ _
  let w := ∫ ω, F ω ∂R
  have h₀ : heat R X τ g s = total w := by
    unfold w
    rw [← total.integral_comp_comm hi]
    apply integral_congr_ae
    filter_upwards with ω
    by_cases ht : s < τ ω <;> simp [killed,F,ht,h.initial_total]
  rw [h₀,← (total_series w).tsum_eq]
  apply tsum_congr
  intro n
  change proj n (∫ ω, F ω ∂R) = _
  rw [← (proj n).integral_comp_comm hi,contribution,mul_left_comm,← he _ hs,heat,
    ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with ω
  by_cases ht : s < τ ω
  · rw [show F ω = h.data.value (X (ω,s)) by simp [F,ht]]
    change _ = coefficient B n g * (if s < τ ω then φ n (X (ω,s)) else 0)
    rw [ite_eq_left ht]
    rfl
  simp [F,killed,ht]

#print axioms initial_total
#print axioms heat_of_modes

end Input
end Unique

end NonLocalLib.Application.H4.Fifth
