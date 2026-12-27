module

public import NonLocalLib.Application.E4BoundCost
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# E4 · The local energy inequality with nonzero forcing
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

def baseCost (μ : Measure E) (p σ τ d R : ℝ) :=
  priceCoeff μ p σ τ * d^(stretch (dim E) p σ) * R^(-σ)

def sourceCoeff (p : ℝ) := (2:ℝ)^p*2

omit [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] [NormedSpace ℝ E] in
theorem mult_zero (hp : 1 < p) (t : ℝ) (u : E → ℝ)
    {φ : E → ℝ} (hx : φ x = 0) : multiplier p (above u t) φ x = 0 := by
  rw [multiplier,hx,zero_rpow (zero_lt_one.trans hp).ne',mul_zero]

omit [NormedAddCommGroup E] [BorelSpace E] [FiniteDimensional ℝ E] [NormedSpace ℝ E] [μ.IsAddHaarMeasure] in
theorem source_compare (hn : ∀ x, 0 ≤ w x) (hz : ∀ x ∉ B, w x = 0)
    (hb : B ⊆ Ω) (f : E → ℝ) :
    (∫ x in Ω, f x * w x ∂μ) ≤ ∫ x in B, |f x| * w x ∂μ := by
  have h (x : E) (hx : x ∉ B) : f x * w x = 0 := by rw [hz _ hx,mul_zero]
  have h' (x : E) (hx : x ∉ Ω) : f x * w x = 0 := h x fun h => hx (hb h)
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero h',
    ← setIntegral_eq_integral_of_forall_compl_eq_zero h]
  refine (le_abs_self _).trans (abs_integral_le_integral_abs.trans_eq ?_)
  simp_rw [abs_mul,abs_of_nonneg (hn _)]

theorem energy_local (hp : 1 < p) (hs : 0 < σ) (hk : 0 ≤ k) (hH : 0 < H)
    (hd : 1 ≤ d) (hR : 0 < R) (hr : r ≤ R) (hτ : 0 < τ) (hρ : τ*R ≤ r)
    (ht : t-k = H/d) (hc : Ramp o r (R/d) φ) (hin : ball o r ⊆ Ω)
    (hu : Dirichlet μ Ω Ω' p (dim E+σ) f u) (hT : tailSize μ p σ u o (τ*R) ≤ H)
    (hgain : Integrable (gain p (dim E+σ)) μ) :
    let v := product (above u t) φ
    let w := multiplier p (above u t) φ
    amount (μ.restrict (ball o r)) p σ v ≤ baseCost μ p σ τ d R *
      moment μ (ball o r) p k u + sourceCoeff p * (∫ x in ball o r, |f x| * w x ∂μ) := by
  let B := ball o r
  let w := multiplier p (above u t) φ
  let J := moment μ B p k u
  have hJ : 0 ≤ J := integral_nonneg (trunc_pos _ _ _)
  have hd' := zero_lt_one.trans_le hd
  have ht' : 0 < t-k := ht.symm ▸ div_pos hH hd'
  have hl := (sub_pos.mp ht').le
  have ha : 0 ≤ dim E+σ := add_nonneg (Nat.cast_nonneg _) hs.le
  have hg := div_pos hR hd'
  have hz (x : E) (hx : x ∉ B) : w x = 0 := mult_zero hp t u (hc.cut.support _ hx)
  have hn (x : E) : 0 ≤ w x := mul_nonneg (nonneg _) (rpow_nonneg (hc.pos _) _)
  have h₀ := source_compare (μ := μ) hn hz (Subset.rfl : B ⊆ B) f
  have htest := (test_space hp (hk.trans hl) hg hc hu.localSpace hgain).2
  obtain ⟨hi,hi',he⟩ := hu.split hp hin htest hz
  have hlocal := restrict_space hu.localSpace (hin.trans hu.incl)
  have h₁ := cross_integral hp hk ht' hd hR hr ha hc (mul_pos hτ hR) hρ hlocal hu.tail hi'
  rw [ht, mul_left_comm _ (moment _ _ _ _ _)] at h₁
  have h₂ := h₁.trans (mul_le_mul_of_nonneg_left (tail_cancel hp hτ hH hR hd σ u o hT) hJ)
  have h₃ := mul_le_mul_of_nonneg_right (bulk_cancel hp hR hd μ σ) hJ
  have hi₀ := interior_estimate hp hk hl hg hc hlocal hgain hi
  refine hi₀.trans ?_
  unfold baseCost priceCoeff sourceCoeff
  have h₄ := he.trans_le h₀
  have h₅ : 0 < (2:ℝ)^p := by positivity
  dsimp only [J,B,w] at h₂ h₃ h₄ ⊢
  linarith only [mul_le_mul_of_nonneg_left h₄ h₅.le,mul_le_mul_of_nonneg_left h₂ h₅.le,
    mul_le_mul_of_nonneg_left h₃ h₅.le]

#print axioms energy_local

end NonLocalLib.Application.E4.Bound
