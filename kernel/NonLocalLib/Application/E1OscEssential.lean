module

public import NonLocalLib.Application.E1OscForced
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# E4 · Actual essential supremum and the local almost-everywhere bound
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.E1.Osc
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

variable {Q : ℝ≥0∞}

def normOn (μ : Measure E) (u : E → ℝ) (o : E) (r : ℝ) (Q : ℝ≥0∞) :=
  (eLpNorm u Q (μ.restrict (ball o r))).toReal

theorem local_sup (hp : 1 < p) (hs : 0 < σ) (hs' : σ < p)
    (hu : Solution μ Ω p (dim E+σ) L K₀ f u)
    (hin : ball o R ⊆ Ω) (hR : 0 < R) (hr : R/2 ≤ r) (hr' : r < R)
    (hb : b ≤ 1) (hg : dim E*b < σ)
    (hf : Source (μ.restrict (ball o R)) b F f) :
    eLpNorm u ∞ (μ.restrict (ball o r)) ≠ ∞ ∧
      ∀ᵐ x ∂μ.restrict (ball o r), |u x| ≤ normOn μ u o r ∞ := by
  have hτ : 1/2 ≤ r/R := (le_div_iff₀ hR).mpr (by linarith)
  have hτ' := (div_lt_one hR).mpr hr'
  obtain ⟨H,_,hH⟩ := local_side hp hs hs' hu hin hR hτ hτ' hb hg hf
  obtain ⟨A,_,hA⟩ := local_side hp hs hs' hu.neg hin hR hτ hτ' hb hg hf.neg
  rw [div_mul_cancel₀ _ hR.ne'] at hH hA
  have hh : ∀ᵐ x ∂μ.restrict (ball o r), ‖u x‖ ≤ max A H := by
    filter_upwards [hH,hA] with x hx hy
    rw [Real.norm_eq_abs,abs_le]
    exact ⟨neg_le.mp (hy.trans (le_max_left _ _)),hx.trans (le_max_right _ _)⟩
  unfold normOn
  rw [eLpNorm_exponent_top hu.measurable.aestronglyMeasurable]
  have h := (lt_of_le_of_lt (eLpNormEssSup_le_of_ae_bound hh) ENNReal.ofReal_lt_top).ne
  refine ⟨h,?_⟩
  filter_upwards [ae_le_eLpNormEssSup (μ := μ.restrict (ball o r)) (f := u)] with x hx
  simpa only [toReal_eNorm,Real.norm_eq_abs] using ENNReal.toReal_mono h hx

end NonLocalLib.Application.E1.Osc
