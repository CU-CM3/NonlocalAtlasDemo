module

public import NonLocalLib.Application.E5ParabolicRepresentative
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The regular representative of a mass-conserving L¹ evolution
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.E5Parabolic
open MeasureTheory Filter Topology Set Metric
open Module Real
open scoped ENNReal NNReal RealInnerProductSpace Classical ContDiff

open NonLocalLib.Kernel ImplicitFlow
open E6EulerSpatial E6EulerWeakStep
open E6Continue.Linear E6StepMoment
open E6MildTests E6Conservation E12Energy E5Tests
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] [Nontrivial E]
    {μ : Measure E} [μ.IsAddHaarMeasure] {x y z : E}
    {a b e j s t h k d c p m w l A B C D L M K H α β δ κ θ ε q r R : ℝ}
    {u v f g φ ψ : E → ℝ}
local notation "dim" => finrank ℝ E
local notation "α₁" => exponent E 1
local notation "bond" => jumps μ 1 c
variable {G P T : Energy (jumps μ 1 c)} {D₁ W₀ W₁ : E → ℝ}

variable {U V : ℕ → E → ℝ} {n i l₀ : ℕ} {τ : ℝ}

variable {b' t₀ t₁ α₀ ξ : ℝ}

open E6Mild E6EulerGrid E6EulerConvergence E6EulerContinuity ContractiveExtension
variable {J : Resolver μ} {F : ℝ≥0 → bounded μ → bounded μ} {w₀ : bounded μ}
    {x₀ y₀ : Lp ℝ 1 μ} {X Y : ℕ → Lp ℝ 1 μ} {s₀ s₁ : ℝ≥0}

variable (hf : Flow μ c m J F) (hb : Datum μ B w₀)

variable {W : ℝ≥0 → Lp ℝ 1 μ} {P₀ : ℝ≥0 → E → ℝ} {a₀ : ℝ≥0}

variable {T₀ : ContractiveExtension.Flow (bounded μ)}

variable {H₀ : ℝ≥0 → ℝ}

theorem Flow.regular (hf : Flow μ c m J T₀.run) (Z : Constants μ c m)
    (he : ∀ t, W t = T₀.evolve t x₀)
    (hm : ∀ t > (0:ℝ≥0), (∫ x, W t x ∂μ) = ∫ x, x₀ x ∂μ)
    (hB : ∀ t > (0:ℝ≥0), 0 ≤ H₀ t)
    (hs : ∀ t > (0:ℝ≥0), eLpNorm (⇑(W t)) ⊤ μ ≤ ENNReal.ofReal (H₀ t)) :
    Representative μ x₀ W Z.rate H₀ := by
  have hC (t : ℝ≥0) (ht : 0 < t) := smoothing_cap (hB t ht) (hs t ht)
  by_cases hx : 0 ≤ x₀
  · have hw := hf.restart hx he (fun t ht => (hs t ht).trans_lt ENNReal.ofReal_lt_top)
    obtain ⟨P₀,hv⟩ := hf.values hw
    have hR (t : ℝ≥0) (ht : 0 < t) (x : E) :=
      lifted_range hf.power (hB t ht) (hf.restarted hw ht).choose_spec.2.1
        (hC t ht) (hv t ht) x
    refine ⟨fun s x => (P₀ s x)^m⁻¹,?_,fun _ => ⟨hf.strip hw hv Z,?_⟩⟩
    · intro t ht
      exact ⟨hf.identify hw hv ht,fun x =>
        (abs_of_nonneg (hR t ht x).1).trans_le (hR t ht x).2⟩
    intro t ht x
    exact ⟨(hR t ht x).1,fun hn =>
      hf.strict hw hv ht ((hm t ht).symm ▸ mass_pos hx hn) x⟩
  exact signed_values hx hB hC

#print axioms Flow.regular

end NonLocalLib.Application.E5Parabolic
