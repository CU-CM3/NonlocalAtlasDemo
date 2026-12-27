module

public import NonLocalLib.Application.E6LocalOrderMass
public import NonLocalLib.Application.E6LocalOrderRecover
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# An integrable envelope above every positive pressure level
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

def level (ε t : ℝ) := max (t-ε) 0

theorem level_cont (ε : ℝ) : Continuous (level ε) := by unfold level; fun_prop

theorem level_mono (ε : ℝ) : Monotone (level ε) :=
  fun _ _ h => max_le_max (sub_le_sub h le_rfl) le_rfl

theorem level_le (he : 0 ≤ ε) (t : ℝ) : |level ε t| ≤ |t| := by
  rw [level,abs_of_nonneg (le_max_right _ _)]
  exact max_le ((sub_le_self _ he).trans (le_abs_self _)) (abs_nonneg _)

omit [Nontrivial E] in
theorem LocalStep.pressure_tail (t : LocalStep m h w f) (hm : 0 < m) (he : 0 < ε) :
    ∃ g : E → ℝ, Measurable g ∧ Integrable g ∧
      ∀ᵐ x, |pressure m (w x)| ≤ ε + g x := by
  obtain ⟨B,hB⟩ := t.pressure_bound hm
  obtain ⟨δ,hδ,hd⟩ := Metric.continuousAt_iff.mp ((pcontinuous hm).continuousAt (x := 0)) ε he
  refine ⟨fun x => |w x| * (|B|/δ),t.meas.norm.mul measurable_const,t.finite.abs.mul_const _,?_⟩
  filter_upwards [hB] with x hx
  rcases lt_or_ge |w x| δ with hu | hu
  · have h₀ := hd (x := w x) (by simpa only [Real.dist_eq,sub_zero] using hu)
    rw [pressure_zero,Real.dist_eq,sub_zero] at h₀
    exact h₀.le.trans (le_add_of_nonneg_right (by positivity))
  apply hx.trans
  have ha : |B| = δ * (|B|/δ) := by field_simp
  exact (le_abs_self B).trans ((ha.le.trans (mul_le_mul_of_nonneg_right hu
    (by positivity : 0 ≤ |B| / δ))).trans (le_add_of_nonneg_left he.le))

end NonLocalLib.Application.E6Continue.Spectral.LocalOrder
