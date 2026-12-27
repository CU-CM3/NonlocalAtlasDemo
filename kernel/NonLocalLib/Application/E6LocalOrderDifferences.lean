module

public import NonLocalLib.Application.E6LocalOrderLevel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The difference of any two stationary solutions of the same problem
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

def pd (m : ℝ) (w u : E → ℝ) := (pressure m ∘ w) - (pressure m ∘ u)

omit [Nontrivial E] [NormedAddCommGroup E] [InnerProductSpace ℝ E] [BorelSpace E]
    [FiniteDimensional ℝ E] in
theorem pd_meas (hm : 0 < m) (hw : Measurable w) (hu : Measurable u) :
    Measurable (pd m w u) :=
  ((pcontinuous hm).measurable.comp hw).sub ((pcontinuous hm).measurable.comp hu)

omit [Nontrivial E] in
theorem pd_cap (hm : 0 < m) (t : LocalStep m h w f) (s : LocalStep m h u f) :
    ∃ B ≥ (0:ℝ), ∀ᵐ x, |pd m w u x| ≤ B := by
  obtain ⟨A,ha⟩ := t.pressure_bound hm
  obtain ⟨D,hd⟩ := s.pressure_bound hm
  refine ⟨|A|+|D|,by positivity,?_⟩
  filter_upwards [ha,hd] with x hx hy
  exact (abs_sub _ _).trans (add_le_add (hx.trans (le_abs_self _)) (hy.trans (le_abs_self _)))

omit [Nontrivial E] in
theorem pd_tail (hm : 0 < m) (t : LocalStep m h w f) (s : LocalStep m h u f) (he : 0 < ε) :
    ∃ g : E → ℝ, Measurable g ∧ Integrable g ∧ ∀ᵐ x, pd m w u x ≤ ε + g x := by
  obtain ⟨g,hg,hi,ha⟩ := t.pressure_tail hm (half_pos he)
  obtain ⟨v,hv,hj,hb⟩ := s.pressure_tail hm (half_pos he)
  refine ⟨g+v,hg.add hv,hi.add hj,?_⟩
  filter_upwards [ha,hb] with x hx hy
  apply (le_abs_self _).trans
  apply (abs_sub _ _).trans
  exact (add_le_add hx hy).trans_eq (by rw [Pi.add_apply]; ring)

theorem pd_eq (hm : 0 < m) (t : LocalStep m h w f) (s : LocalStep m h u f)
    (hd : ContDiff ℝ ∞ η) (hk : HasCompactSupport η) (x : E) :
    h * localTest (pd m w u) (reflectTest η x) = -blend η (w-u) x := by
  let ψ := reflectTest η x
  have h₁ := reflectTest_smooth hd x
  have h₂ := reflectTest_compact hk x
  have ha : localTest (pd m w u) ψ =
      localTest (pressure m ∘ w) ψ - localTest (pressure m ∘ u) ψ := by
    simp only [pd,localTest,Pi.sub_apply,mul_sub]
    exact integral_sub (t.flux_int hm h₁ h₂) (s.flux_int hm h₁ h₂)
  have hc : blend η (w-u) x = E5Tests.dual volume w ψ - E5Tests.dual volume u ψ := by
    rw [blend]
    obtain ⟨K,hK⟩ := h₂.exists_bound_of_continuous h₁.continuous
    have hb := Eventually.of_forall (f := ae (volume : Measure E)) hK
    unfold E5Tests.dual
    rw [← integral_sub (t.finite.mul_bdd h₁.continuous.aestronglyMeasurable hb)
      (s.finite.mul_bdd h₁.continuous.aestronglyMeasurable hb)]
    exact integral_congr_ae (Eventually.of_forall fun y => by
      simp only [Pi.sub_apply]; ring)
  rw [ha,mul_sub,← t.equation _ h₁ h₂,← s.equation _ h₁ h₂,hc]
  ring

end NonLocalLib.Application.E6Continue.Spectral.LocalOrder
