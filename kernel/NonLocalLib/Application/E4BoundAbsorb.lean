module

public import NonLocalLib.Application.E4BoundCounts
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# E4 · Absorbing the inhomogeneous term by dilation of thresholds
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.E4.Bound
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


theorem absorb {B : ℝ} (hm : 0 < m) (hp : 1 < p) (hV : 0 < V) (hD : 0 ≤ D)
    (h : Y ≤ A + D*B)
    (ha : 4*A ≤ m*massRatio N*V^p)
    (hc : 4*(D*C) ≤ m*massRatio N*V^p)
    (hb : ∀ t : ℝ, 1 < t → Y ≤ m*massRatio N*(t*V)^p → B ≤ t*C) :
    Y ≤ m*massRatio N*V^p := by
  let M := m*massRatio N*V^p
  have hm' : 0 < M := mul_pos (mul_pos hm (mass_pos _)) (rpow_pos_of_pos hV _)
  by_contra! hy
  let t := Y/M
  have ht : 1 < t := (one_lt_div hm').mpr hy
  have htt := zero_lt_one.trans ht
  have he : Y = t*M := (div_mul_cancel₀ Y hm'.ne').symm
  have hh : Y ≤ m*massRatio N*(t*V)^p := by
    rw [he, mul_rpow htt.le hV.le, mul_left_comm _ (t^p)]
    exact mul_le_mul_of_nonneg_right (show t ≤ t^p by simpa using rpow_le_rpow_of_exponent_le ht.le hp.le) hm'.le
  have h₁ := mul_le_mul_of_nonneg_left (hb t ht hh) hD
  have h₂ := mul_le_mul_of_nonneg_left hc htt.le
  change 4*A ≤ M at ha
  change t*(4*(D*C)) ≤ t*M at h₂
  linarith only [ha,he,h₁,h₂,h,hy,hm']

def budget (μ : Measure E) (p R V : ℝ) :=
  capacity μ R * massRatio (dim E) * V^p

def work (μ : Measure E) (p σ b F R V : ℝ) :=
  F * (capacity μ R)^(1-b) * V * layerCost (dim E) p σ b

theorem moment_bound [Nontrivial E] [IsFiniteMeasure (μ.restrict B)]
    (hp : 1 < p) (hs : 0 < σ) (hb : b ≤ 1) (hg : dim E*b < σ)
    (hR : 0 < R) (hV : 0 < V)
    (hv : Measurable v) (hi : Integrable (pth p v) (μ.restrict B))
    (hJ : Integrable (density p (dim E+σ) v) ((μ.restrict B).prod (μ.restrict B)))
    (hgap : ∀ x, v x ≠ 0 → closedBall x R ⊆ B)
    (hm : count (μ.restrict B) v 0 ≤ capacity μ R)
    (hfm : Measurable f) (hf : Source (μ.restrict B) b F f)
    (hw : Measurable w) (hn : ∀ x, 0 ≤ w x) (hle : ∀ x, w x ≤ v x)
    (hD : 0 ≤ D)
    (h : amount (μ.restrict B) p σ v ≤ A + D*(∫ x in B, |f x| * w x ∂μ))
    (ha : 4*(R^σ*(rowFactor μ*A)) ≤ budget μ p R V)
    (hc : 4*(R^σ*(rowFactor μ*D)*work μ p σ b F R V) ≤ budget μ p R V) :
    (∫ x in B, pth p v x ∂μ) ≤ budget μ p R V := by
  have hf₀ := rowFactor_pos μ
  have hp' := zero_lt_one.trans hp
  have h₀ := capacity_pos μ hR
  have he := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h hf₀.le)
    (rpow_nonneg hR.le σ)
  rw [mul_add, mul_add,← mul_assoc (rowFactor μ) D, ← mul_assoc (R^σ) (rowFactor μ * D)] at he
  refine le_trans ?_ (absorb h₀ hp hV (by positivity) he ha hc ?_)
  · have eh : excess 0 v = v := by
      ext1 x
      simp [excess,max_eq_left ((hn x).trans (hle x))]
    have hi' := level_moment hp' hs hR hv hi hJ le_rfl hgap hm
    rw [eh] at hi'
    exact hi'
  intro t ht he'
  have ht' := zero_lt_one.trans ht
  have hc' := level_counts hp' hs hR (mul_pos ht' hV) hv hi hJ hgap hm he'
  refine (hf.sum dim_pos hp hb hg h₀ (mul_pos ht' hV) hfm hv hw hn hle hc').2.trans_eq ?_
  unfold work
  ring

#print axioms moment_bound

end NonLocalLib.Application.E4.Bound
