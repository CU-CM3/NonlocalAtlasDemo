module

public import NonLocalLib.Application.E3LowerPayment
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# E3 · Integrating both terms of the pair estimate
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.E3.Lower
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


open E3.MeasureData E2.Harnack
variable {A₁ K₂ c₁ d₃ d₄ z₁ θ₀ d₀' : ℝ}

def lifted (μ : Measure E) (u : E → ℝ) (o : E) (r q : ℝ) :=
  ∫ x in ball o r, level (u x)^q ∂μ

theorem bill_total (hR : 0 < R) (hg : Integrable (gain p (dim E+σ)) μ)
    (hm : IntegrableOn (fun x => level (u x)^((1+d)*(p-1))) (ball o r) μ)
    (ht : Remote μ p (dim E+σ) (minus u)) (L β : ℝ) :
    let b := bill p (dim E+σ) L β d o R r u
    Integrable b (μ.prod μ) ∧
      (∫ z, b z ∂μ.prod μ) = L*rise p β * (lifted μ u o r ((1+d)*(p-1)) *
        ((R/8)^(-σ)*price μ p σ) + (16:ℝ)^(dim E+σ) *
        (μ.real (ball o r) * outside μ p σ (minus u) o R)) := by
  let V := heightIn ((1+d)*(p-1)) o r u
  let P := scaled p (dim E+σ) (R/8) (E:=E)
  let Q := (ball o r).indicator (fun _ => (1:ℝ))
  let G := (ball o R)ᶜ.indicator (far p (dim E+σ) (minus u) o)
  have hV : Integrable V μ := (integrable_indicator_iff measurableSet_ball).mpr hm
  obtain ⟨hP,hp⟩ := scale_gain (by positivity : 0 < R/8) hg
  have hQ : Integrable Q μ := (integrable_indicator_iff measurableSet_ball).mpr
    (integrableOn_const (measure_ball_lt_top.ne))
  have hG : Integrable G μ := (integrable_indicator_iff measurableSet_ball.compl).mpr (ht o R hR)
  have he : Integrable (fun z : E × E => V z.1 * P (z.2-z.1)) (μ.prod μ) :=
    (measurePreserving_prod_sub μ μ).integrable_comp_of_integrable (hV.mul_prod hP)
  have hf := (hQ.mul_prod hG).const_mul ((16:ℝ)^(dim E+σ))
  have h₀ := (he.add hf).const_mul (L*rise p β)
  refine ⟨h₀,?_⟩
  have h₁ : (∫ z : E × E, V z.1 * P (z.2-z.1) ∂μ.prod μ) =
      lifted μ u o r ((1+d)*(p-1)) * ((R/8)^(-σ)*price μ p σ) := by
    rw [integral_prod _ he]
    simp only [integral_const_mul, integral_sub_right_eq_self]
    rw [integral_mul_const]
    unfold V P heightIn
    rw [hp,integral_indicator measurableSet_ball]
    rfl
  change (∫ z : E × E, L*rise p β * (V z.1 * P (z.2-z.1) +
    (16:ℝ)^(dim E+σ)*(Q z.1*G z.2)) ∂μ.prod μ) = _
  rw [integral_const_mul, integral_add he hf,h₁,integral_const_mul,integral_prod_mul]
  unfold Q G
  rw [integral_indicator measurableSet_ball,integral_indicator measurableSet_ball.compl,
    setIntegral_const,smul_eq_mul,mul_one]
  rfl

end NonLocalLib.Application.E3.Lower
