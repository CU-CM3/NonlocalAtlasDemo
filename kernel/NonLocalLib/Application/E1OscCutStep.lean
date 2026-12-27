module

public import NonLocalLib.Application.E1OscForcing
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# E1 · From a Caccioppoli bound to a step on nested balls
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

def Budgeted (μ : Measure E) (p σ A R H : ℝ) (u f : E → ℝ) (o : E) : Prop :=
  ∀ (r d t k : ℝ) (φ : E → ℝ),
    1 ≤ d → 0 ≤ k → t-k = H/d → R/2 ≤ r → r ≤ R → Ramp o r (R/d) φ →
    amount (μ.restrict (ball o r)) p σ (product (above u t) φ) ≤
    A * d^(stretch (dim E) p σ) * R^(-σ) * moment μ (ball o r) p k u +
      sourceCoeff p * (∫ x in ball o r, |f x| * multiplier p (above u t) φ x ∂μ)

omit [FiniteDimensional ℝ E] [μ.IsAddHaarMeasure] [BorelSpace E] in
theorem count_cut [IsFiniteMeasure (μ.restrict B)] (hp : 0 < p) (hk : 0 ≤ k)
    (ht : t-k = H/d) (hH : 0 < H) (hd : 0 < d) (hu : Space (μ.restrict B) p a u)
    (hv : Measurable (product (above u t) φ))
    (h : moment μ B p k u ≤ capacity μ ρ * (H/d)^p) :
    count (μ.restrict B) (product (above u t) φ) 0 ≤ capacity μ ρ := by
  have he := div_pos hH hd
  apply (mul_le_mul_iff_left₀ (rpow_pos_of_pos he p)).mp
  refine le_trans (count_le hv (trunc_finite hp hk hu) (trunc_pos p k u) ?_) h
  intro x hx
  have hx' : t < u x := by
    apply exc_lt (v := u) (x := x)
    intro hh
    change 0 < excess t u x * φ x at hx
    simp [hh] at hx
  exact rpow_le_rpow he.le ((show H/d ≤ u x-k by linarith).trans (le_max_left _ _)) hp.le

theorem Scheme.advance [Nontrivial E] (hs : Scheme μ p σ A D Z)
    (hp : 1 < p) (hσ : 0 < σ) (hσ' : σ < p)
    (hb : b ≤ 1) (hg : dim E*b < σ) (hA : 0 ≤ A)
    (hR : 0 < R) (hH : 0 < H)
    (hu : Space (μ.restrict (ball o R)) p (dim E+σ) u)
    (he : Budgeted μ p σ A R H u f o)
    (hm : Measurable f) (hf : Source (μ.restrict (ball o R)) b F f)
    (i : ℕ) (hk : 0 ≤ k) (ht : t-k = H/scale D i) (hr : r ≤ R) (hr' : R/2 ≤ r)
    (hF : 4*(gap μ p Z D R i ^ σ * (rowFactor μ*sourceCoeff p)*
         work μ p σ b F (gap μ p Z D R i) (height H (scale D i))) ≤
       budget μ p (gap μ p Z D R i) (height H (scale D i)))
    (hJ : moment μ (ball o r) p k u ≤ goal μ p Z D R H i) :
    moment μ (ball o (r-2*(R/scale D i))) p t u ≤ goal μ p Z D R H (i+1) := by
  let _ := finite_ball μ o r
  have hd := zero_lt_one.trans_le (hs.at i)
  have h₀ := div_pos hR hd
  have ht' : 0 ≤ t := by linarith only [ht, hk,div_pos hH hd]
  have hc := ramp o r h₀
  have hgain : Integrable (gain p (dim E+σ)) μ :=
    gain_int μ (lt_add_of_pos_right _ hσ) (add_lt_add_right hσ' _)
  have hi : ball o r ⊆ ball o R := ball_subset_ball hr
  have hu' := restrict_space hu hi
  obtain ⟨hv,hw⟩ := test_space hp ht' h₀ hc hu' hgain
  have hp' := zero_lt_one.trans hp
  refine (inner_moment hc h₀ hv.finite).trans (le_trans ?_ (hs.next hp' hR hH i))
  apply moment_bound hp hσ hb hg (hs.gpos hp' hR i) (height_pos hH hd)
    hv.measurable hv.finite hv.seminorm ?_ (count_cut hp' hk ht hH hd hu' hv.measurable hJ)
    hm (hf.shrink hi measurableSet_ball) hw.measurable
    (fun x => mul_nonneg (nonneg _) (rpow_nonneg (hc.pos x) _)) (weight_le hp hc u t)
    (by unfold sourceCoeff; positivity) (he _ _ _ _ _ (hs.at i) hk ht hr' hr hc)
    (hs.bulk_estimate hp' hσ hA hR hH i hJ) hF
  intro x hx
  exact (closedBall_subset_closedBall (hs.gle hp' hR i)).trans
    (hc.innerGap x (right_ne_zero_of_mul hx))

end NonLocalLib.Application.E1.Osc
