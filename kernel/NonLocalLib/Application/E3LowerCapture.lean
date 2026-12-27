module

public import NonLocalLib.Application.E3LowerRaise
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# E3 · The second test captures the source on the quarter ball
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

variable {Q : ℝ≥0∞} {d₁ d₂ lam₀ L₀ C₀ J₁ G₀ I₀ P₀ V₀ Y₁ M₁ H₂ C₁ C₂ U₀ : ℝ}

open E3.Excess E3Signed E3Transfer
open scoped ContDiff
variable {ν : Measure E} {Φ : ℝ → ℝ}
variable {J₂ P₂ T₂ γ₀ A₀ D₀ X₀ O₀ δ₁ τ₀ b₂ J₃ K₁ : ℝ}


open E3.MeasureData E2.Harnack
variable {A₁ K₂ c₁ d₃ d₄ z₁ θ₀ d₀' : ℝ}

omit [Nontrivial E] [FiniteDimensional ℝ E] [NormedSpace ℝ E]
    [μ.IsAddHaarMeasure] in
theorem capture (hp : 1 < p) (hb : 0 < β) (hm : Measurable u)
    (hf : Integrable f μ) (hn : ∀ x, 0 ≤ f x) (hφ : Ramp o (R/2) (R/8) φ) :
    (∫ x in ball o (R/4), f x ∂μ) ≤ ∫ x, f x * probe p β 1 u φ x ∂μ := by
  have h₀ := zero_lt_one.trans hp
  have hg := probe_pos p hb zero_le_one le_rfl hφ u
  have ht (x : E) : probe p β 1 u φ x ≤ 2 :=
    (mul_le_mul (mask_bounds hb zero_le_one le_rfl (u x)).2
      (rpow_le_one (hφ.pos x) (hφ.top x) h₀.le)
        (rpow_nonneg (hφ.pos x) _) two_pos.le).trans_eq (mul_one _)
  have hi : Integrable (fun x => f x * probe p β 1 u φ x) μ := by
    refine (hf.mul_const 2).mono_nonneg (hf.aestronglyMeasurable.mul ?_)
      (Eventually.of_forall fun x => mul_nonneg (hn x) (hg x))
      (Eventually.of_forall fun x => mul_le_mul_of_nonneg_left (ht x) (hn x))
    have := hφ.cut.meas
    apply Measurable.aestronglyMeasurable
    unfold probe mask level
    fun_prop
  refine le_trans ?_ (setIntegral_le_integral hi
    (Eventually.of_forall fun x => mul_nonneg (hn x) (hg x)) (s:=ball o (R/4)))
  refine integral_mono_ae hf.restrict hi.restrict ?_
  filter_upwards [ae_restrict_mem measurableSet_ball] with x hx
  have h₁ := hφ.inner x (by rw [show R/2-2*(R/8)=R/4 by ring];exact hx)
  rw [probe,h₁,one_rpow,mul_one]
  exact le_mul_of_one_le_right (hn x) (mask_bounds hb zero_le_one le_rfl _).1

theorem capture_bound (hp : 1 < p) (hs : 0 < σ) (hs' : σ < p)
    (hb : 0 < β) (hb' : β ≤ 1) (h : Normal μ Ω p σ L K₀ f u o R)
    (hf : Integrable f μ) (hm : Lift μ u o R (R/2) ((1+β)*(p-1)) A) :
    R^σ * (∫ x in ball o (R/4), f x ∂μ) ≤ R^(dim E)*allowance μ p σ L β A := by
  have hR := h.radius
  have hd : Dual β 1 β := Or.inr ⟨rfl,rfl⟩
  have hφ := ramp o (R/2) (by positivity : 0 < R/8)
  obtain ⟨hg,he,hg'⟩ := tally hp hs hs' hb hb' hd (by linarith) hφ h hm
  have h₁ := capture hp hb h.sol.measurable hf h.source hφ
  rw [← he] at h₁
  exact (mul_le_mul_of_nonneg_left (h₁.trans
    (integral_mono hg hg.abs (fun _ => le_abs_self _))) (rpow_nonneg hR.le _)).trans hg'

end NonLocalLib.Application.E3.Lower
