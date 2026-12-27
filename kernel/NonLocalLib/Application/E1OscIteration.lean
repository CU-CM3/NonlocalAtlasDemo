module

public import NonLocalLib.Application.E1OscCutStep
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# E1 · A one-sided bound from a small initial moment and small load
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

theorem Scheme.integrate [Nontrivial E] (hs : Scheme μ p σ A D Z)
    (hp : 1 < p) (hσ : 0 < σ) (hσ' : σ < p)
    (hb : b ≤ 1) (hg : dim E*b < σ) (hA : 0 ≤ A)
    (hR : 0 < R) (hH : 0 < H)
    (hu : Space (μ.restrict (ball o R)) p (dim E+σ) u)
    (he : Budgeted μ p σ A R H u f o)
    (hm : Measurable f) (hf : Source (μ.restrict (ball o R)) b F f)
    (hτ : 1/2 ≤ τ) (ht : τ < 1) (hD : 4/(1-τ) ≤ D)
    (hF : ∀ i, 4*(gap μ p Z D R i ^ σ * (rowFactor μ*sourceCoeff p)*
         work μ p σ b F (gap μ p Z D R i) (height H (scale D i))) ≤
       budget μ p (gap μ p Z D R i) (height H (scale D i)))
    (h₀ : moment μ (ball o R) p 0 u ≤ unit μ p Z D * R^(dim E) * H^p) :
    ∀ᵐ x ∂μ.restrict (ball o (τ*R)), u x ≤ H := by
  have hp' := zero_lt_one.trans hp
  have hr (i : ℕ) : rad τ R (scale D i) ≤ R :=
    rad_le ht hR (zero_lt_one.trans_le (hs.at i)) (hD.trans (scale_ge hs.pos i))
  have hl (i : ℕ) := rad_inner hR (zero_lt_one.trans_le (hs.at i)) τ
  have hk (i : ℕ) := floor_nn hH ((by norm_num : (2:ℝ) ≤ 8).trans
    (hs.base.trans (scale_ge hs.pos i)))
  have h (i : ℕ) : moment μ (ball o (rad τ R (scale D i))) p (floorAt H (scale D i)) u ≤
      goal μ p Z D R H i := by
    induction i with
    | zero =>
      rw [goal_start μ hs.pos hR hH]
      exact (submoment hp' le_rfl (hk 0) (ball_subset_ball (hr 0)) hu).trans h₀
    | succ i ih =>
      rw [scale_next,rad_next]
      exact hs.advance hp hσ hσ' hb hg hA hR hH hu he hm hf i (hk i) (floor_next H _)
        (hr i) ((show R/2 ≤ τ*R by nlinarith).trans (hl i)) (hF i) ih
  apply from_zero hp' hH.le (restrict_space hu (ball_subset_ball ((hl 0).trans (hr 0))))
  refine hs.decay hp' hR hH (fun i => le_trans ?_ (h i))
  exact submoment hp' (hk i) (floor_le hH (zero_lt_one.trans_le (hs.at i)))
    (ball_subset_ball (hl i)) (restrict_space hu (ball_subset_ball (hr i)))

omit [BorelSpace E] [FiniteDimensional ℝ E] [μ.IsAddHaarMeasure] in
theorem Scheme.raise (hs : Scheme μ p σ A D Z) (hp : 0 < p) (hd : D ≤ d) :
    Scheme μ p σ A d Z :=
  ⟨hs.base.trans hd,hs.power,fun x hx => hs.bulk x (hd.trans hx),
    hs.step.trans (rpow_le_rpow hs.pos.le hd hp.le)⟩

#print axioms Scheme.integrate

end NonLocalLib.Application.E1.Osc
