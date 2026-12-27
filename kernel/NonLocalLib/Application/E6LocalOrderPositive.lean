module

public import NonLocalLib.Application.E6LocalOrderIntegrable
public import NonLocalLib.Application.E6LocalOrderDifferences
public import NonLocalLib.Application.E6LocalOrderTestSign
public import NonLocalLib.Application.E6LocalOrderUnblend
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Vanishing of the positive-level pairing for two solutions with identical data
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.E6Continue.Spectral.LocalOrder
open MeasureTheory Filter Topology Set Metric
open Real
open scoped ENNReal NNReal Classical BigOperators

open E6Mild E6MildTests E6StepMoment E5Tests
open NonLocalLib.Kernel ImplicitFlow ContractiveExtension
open E6Conservation E12Energy Module FourierTransform
open scoped ContDiff RealInnerProductSpace
open E6TimePairing E6Dissipation E6Coercivity E6EulerSpatial
open Variation

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]
    {σ c r m a b h p q K B s d δ ε A D : ℝ} {φ ψ w v u g f : E → ℝ} {ξ z : E}
    {S M H : ℕ → ℝ} {V : ℕ → E → ℝ}

variable {η : E → ℝ} {β : ContDiffBump (0:E)}

variable [Nontrivial E]

theorem difference_sign (hm : 0 < m) (hh : 0 ≤ h)
    (t : LocalStep m h w f) (s : LocalStep m h u f) (he : 0 < ε) :
    (∫ x, (w-u) x * level ε (pd m w u x)) ≤ 0 := by
  obtain ⟨B,hB,hb⟩ := pd_cap hm t s
  obtain ⟨g,hg,hi,ht⟩ := pd_tail hm t s he
  have hu := pd_meas hm t.meas s.meas
  have hc := level_cont ε
  let V := fun (n : ℕ) => level ε ∘ blend (kernelAt E n) (pd m w u)
  have hV (n : ℕ) : Measurable (V n) :=
    hc.measurable.comp (blend_meas (smooth_k n).continuous.measurable hu)
  have h₁ (n : ℕ) (x : E) : |V n x| ≤ B :=
    (level_le he.le _).trans (unit_blend (bump E n) hb x)
  apply transfer_nonpositive (t.meas.sub s.meas) (t.finite.sub s.finite) hV h₁
    (hc.measurable.comp hu) (hb.mono fun _ hx => (level_le he.le _).trans hx)
  · filter_upwards [blend_ae (loc_int hu hb)] with x hx
    exact (hc.tendsto _).comp hx
  · intro n
    exact test_nonpositive (level_mono _) hc hh (smooth_k n) (compact_k n) hu hB hb
      (integrable_level hu hb hg hi ht n) (pd_eq hm t s (smooth_k n) (compact_k n))

theorem difference_zero (hm : 0 < m) (hh : 0 ≤ h)
    (t : LocalStep m h w f) (s : LocalStep m h u f) (he : 0 < ε) :
    ∀ᵐ x, (w-u) x * level ε (pd m w u x) = 0 := by
  obtain ⟨B,_,hb⟩ := pd_cap hm t s
  have hu := pd_meas hm t.meas s.meas
  have hi : Integrable (fun x => (w-u) x * level ε (pd m w u x)) :=
    (t.finite.sub s.finite).mul_bdd ((level_cont ε).measurable.comp hu).aestronglyMeasurable
      (c := B) (hb.mono fun _ hx => (level_le he.le _).trans hx)
  have hn (x : E) : 0 ≤ (w-u) x * level ε (pd m w u x) := by
    rcases le_total (u x) (w x) with h₀|h₀
    · exact mul_nonneg (sub_nonneg.mpr h₀) (le_max_right _ _)
    have hp : pd m w u x ≤ 0 := sub_nonpos.mpr ((pressure_strict hm).monotone h₀)
    rw [level,max_eq_right (sub_nonpos.mpr (hp.trans he.le)),mul_zero]
  exact (integral_eq_zero_iff_of_nonneg hn hi).mp
    (le_antisymm (difference_sign hm hh t s he) (integral_nonneg hn))

end NonLocalLib.Application.E6Continue.Spectral.LocalOrder
