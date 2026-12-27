module

public import NonLocalLib.Application.E4BoundChain
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# E4 · From moment decay to an almost everywhere bound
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


variable {g L : ℝ} {J : E → ℝ}

open TestSplit

variable {ρ τ : ℝ}

omit [BorelSpace E] in
theorem to_zero (μ : Measure E) [μ.IsAddHaarMeasure] (hp : 0 < p) (hR : 0 < R)
    (hD : 1 ≤ D) (hH : 0 < H) (hZ : 1 ≤ Z)
    (h : ∀ i, A ≤ target μ p R H Z (scale D i)) : A ≤ 0 := by
  have hD' := zero_lt_one.trans_le hD
  have ht : Tendsto (fun i => H/scale D i) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (scale_tends hD')
  have hr := (ht.rpow_const (p := p) (Or.inr hp.le)).const_mul (capacity μ R)
  rw [zero_rpow hp.ne',mul_zero] at hr
  refine ge_of_tendsto' hr (fun i => (h i).trans ?_)
  have hd := hD.trans (scale_ge hD' i)
  have hd' := zero_lt_one.trans_le hd
  have hw := width_pos hR hd' Z
  have hle := (width_le hR hd hZ).trans (div_le_self hR.le hd)
  have h₀ := rpow_le_rpow hw.le hle (show 0 ≤ dim E from Nat.cast_nonneg _)
  exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left h₀ (unit_pos μ).le) (by norm_num : (0:ℝ) ≤ 2))
    (rpow_nonneg (div_pos hH hd').le _)

omit [BorelSpace E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [μ.IsAddHaarMeasure] in
theorem from_zero (hp : 0 < p) (hH : 0 ≤ H) (hu : Space (μ.restrict B) p a u)
    (h : moment μ B p H u ≤ 0) :
    ∀ᵐ x ∂μ.restrict B, u x ≤ H := by
  have hz := le_antisymm h (integral_nonneg (trunc_pos p H u))
  have he := (integral_eq_zero_iff_of_nonneg (show 0 ≤ trunc p H u from trunc_pos _ _ _)
    (trunc_finite hp hH hu)).mp hz
  filter_upwards [he] with x hx
  apply sub_nonpos.mp
  have h₀ := (rpow_eq_zero (nonneg _) hp.ne').mp hx
  exact (le_max_left _ _).trans_eq h₀

omit [BorelSpace E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [μ.IsAddHaarMeasure] in
theorem submoment (hp : 0 < p) (hk : 0 ≤ k) (ht : k ≤ t) (hin : S ⊆ B)
    (hu : Space (μ.restrict B) p a u) :
    moment μ S p t u ≤ moment μ B p k u := by
  have hl : μ.restrict S ≤ μ.restrict B := Measure.restrict_mono hin le_rfl
  apply (integral_mono ((trunc_finite hp (hk.trans ht) hu).mono_measure hl)
    ((trunc_finite hp hk hu).mono_measure hl) (trunc_mono hp ht u)).trans
  exact setIntegral_mono_set (trunc_finite hp hk hu)
    (Eventually.of_forall (trunc_pos _ _ _)) (Eventually.of_forall hin)

end NonLocalLib.Application.E4.Bound
