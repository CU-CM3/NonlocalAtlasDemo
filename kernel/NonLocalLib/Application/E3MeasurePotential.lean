module

public import NonLocalLib.Application.E3MeasurePortion
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# E3 · A finite Wolff potential on a punctured interval
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.E3.MeasureData
open MeasureTheory Filter Topology Set Metric
open Real
open scoped ENNReal NNReal Classical BigOperators

variable {p s σ a b β γ δ ε l k t r R H V K M F A C D Y d m Z N q : ℝ}
variable {i j : ℕ}

open NonLocalLib.Kernel E12Energy E1InteriorSupport E6Coercivity
open Caccioppoli PowerTest E1InteriorCutoff

variable {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] {μ : Measure E} [μ.IsAddHaarMeasure]
    {S T B Ω Ω' : Set E} {u w f v φ η : E → ℝ} {o x y : E}


variable {g L : ℝ} {J : E → ℝ}

open TestSplit

variable {ρ τ : ℝ}

open E4.Bound
variable {c δ₀ lam U T₀ W P X Y₀ G h z : ℝ}
variable {K₀ : E → E → ℝ}

variable [Nontrivial E]

variable {θ α : ℝ}

open E1.Osc
variable {I J₀ t₀ d₀ h₀ b₀ : ℝ}

open NonLocalLib.Kernel.ImplicitFlow
variable {ξ z₀ y₀ x₀ : E} {ψ κ : E → ℝ} {b₁ j₀ r₁ r₂ r₀ H₀ H₁ : ℝ}

omit [Nontrivial E]

variable {Q : ℝ≥0∞} {d₁ d₂ lam₀ L₀ C₀ J₁ G₀ I₀ P₀ V₀ Y₁ M₁ H₂ C₁ C₂ U₀ : ℝ}

open E3.Excess E3Signed E3Transfer
open scoped ContDiff
variable {ν : Measure E} {Φ : ℝ → ℝ}
variable {J₂ P₂ T₂ γ₀ A₀ D₀ X₀ O₀ δ₁ τ₀ b₂ J₃ K₁ : ℝ}

def density (ν : Measure E) (p σ : ℝ) (o : E) (t : ℝ) :=
  packet (dim E) p σ t (ν.real (ball o t)) / t

/-- This condition accompanies every bound involving the real potential. -/
def FiniteW (ν : Measure E) (p σ : ℝ) (o : E) (R : ℝ) :=
  IntegrableOn (density ν p σ o) (Ioc 0 R) volume

def wolff (ν : Measure E) (p σ : ℝ) (o : E) (R : ℝ) :=
  ∫ t in Ioc 0 R, density ν p σ o t

omit [BorelSpace E] [FiniteDimensional ℝ E] in
theorem density_nn (ν : Measure E) (p σ : ℝ) (o : E) (ht : 0 < t) :
    0 ≤ density ν p σ o t :=
  div_nonneg (packet_nn _ _ _ ht measureReal_nonneg) ht.le

omit [BorelSpace E] [FiniteDimensional ℝ E] in
theorem wolff_nn (ν : Measure E) (p σ : ℝ) (o : E) (R : ℝ) : 0 ≤ wolff ν p σ o R :=
  setIntegral_nonneg measurableSet_Ioc (fun _ h => density_nn ν p σ o h.1)

omit [BorelSpace E] [FiniteDimensional ℝ E] in
theorem FiniteW.small (h : FiniteW ν p σ o R) (hr : r ≤ R) : FiniteW ν p σ o r :=
  IntegrableOn.mono_set h (Ioc_subset_Ioc le_rfl hr)

omit [BorelSpace E] [FiniteDimensional ℝ E] in
theorem FiniteW.part (h : FiniteW ν p σ o R) (hr : 0 ≤ r) (ht : r ≤ t) (ht' : t ≤ R) :
    (∫ x in Ioc t R, density ν p σ o x) ≤ wolff ν p σ o R - wolff ν p σ o r := by
  have hi : IntegrableOn (density ν p σ o) (Ioc r R) volume :=
    IntegrableOn.mono_set h (Ioc_subset_Ioc hr le_rfl)
  have he := setIntegral_union (Ioc_disjoint_Ioc_of_le (le_refl r)) measurableSet_Ioc
    (show IntegrableOn _ _ volume from h.small (ht.trans ht')) hi
  rw [Ioc_union_Ioc_eq_Ioc hr (ht.trans ht')] at he
  unfold wolff
  rw [he,add_sub_cancel_left]
  refine setIntegral_mono_set hi ?_
    (Eventually.of_forall (Ioc_subset_Ioc ht le_rfl))
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
  exact density_nn _ _ _ _ (hr.trans_lt hx.1)

end NonLocalLib.Application.E3.MeasureData
