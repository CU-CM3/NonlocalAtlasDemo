module

public import NonLocalLib.Application.E2HarnackRescale
public import NonLocalLib.Application.E1OscNormalize
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# E2 · Harnack inequality for two points of the inner ball
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.E2.Harnack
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

open E1.Osc E3.Excess
variable {I J₀ t₀ d₀ h₀ b₀ : ℝ}
def pricePair (p σ P K : ℝ) := P*K*(4*2^(σ/(p-1)))

omit [Nontrivial E] [BorelSpace E] [FiniteDimensional ℝ E] [NormedSpace ℝ E] in
theorem exact_lower (h : ∀ᵐ x ∂μ.restrict (ball o r), |u x| ≤ H)
    (hl : ∀ᵐ x ∂μ.restrict (ball o r), A ≤ u x) (hy : y ∈ ball o r) :
    A ≤ precise μ u y := by
  have h' : ∀ᵐ x ∂μ.restrict (ball o r), |u x-(A+H)/2| ≤ (H-A)/2 := by
    filter_upwards [h,hl] with x hx hy'
    rw [abs_le]; constructor <;> linarith only [(abs_le.mp hx).2,hy']
  linarith only [(abs_le.mp (point_value h' hy)).1]

omit [Nontrivial E] [BorelSpace E] [FiniteDimensional ℝ E] in
theorem comparison (hp : 1 < p) (hs : 0 < σ) (hK : 0 < K) (hk : Low μ p σ L K)
    (hP : High μ p σ L P) (hu : Solution μ Ω p (dim E+σ) L K₀ 0 u)
    (hi : ball o R ⊆ Ω) (hn : ∀ᵐ x ∂μ.restrict (ball o R), 0 ≤ u x)
    (hr : 0 < r) (hr' : 2*r ≤ R) (hB : Band μ p σ u o r b₀)
    (hx : x ∈ ball o r) (hy : y ∈ ball o r) :
    precise μ u x ≤ pricePair p σ P K * (precise μ u y + mass μ p σ u o R r) := by
  have ht : 0 < 2*r := by positivity
  have hR := ht.trans_le hr'
  have hn' : ∀ᵐ x ∂μ.restrict (ball o r), 0 ≤ u x :=
    ae_mono (Measure.restrict_mono (ball_subset_ball (by linarith : r ≤ R)) le_rfl) hn
  have hy' := exact_lower hB.near hn' hy
  have hm := mass_nn μ p σ u o hR hr
  apply remove_height (add_nonneg hy' hm)
  intro H hH hh
  let h := 4*2^(σ/(p-1))*H
  have hpos : 0 < h := by unfold h;positivity
  have hle : precise μ u y < h/2 := by
    have he := mul_le_mul_of_nonneg_right (double_ge hp hs) hH.le
    unfold h
    linarith only [hh,hm,hH,he]
  have hb := enable hp hr hR hH (le_trans (le_add_of_nonneg_left hy') hh)
  have hsmall : ¬ ∀ᵐ x ∂μ.restrict (ball o (2*r/2)), h/2 ≤ u x := by
    rw [show 2*r/2 = r by ring]
    exact fun h' => hle.not_ge (exact_lower hB.near h' hy)
  obtain ⟨hj,hf⟩ := hk Ω K₀ u o R _ h hu hi ht hr' hpos hn hb hsmall
  have h₁ := hP Ω K₀ u o r _ hu ((ball_subset_ball hr').trans hi) hr (mul_pos hK hpos) hj hf
  have h₂ := point_value (c := 0) (by simpa only [sub_zero] using h₁) hx
  rw [sub_zero] at h₂
  exact (le_abs_self _).trans (h₂.trans_eq (by unfold pricePair h;ring))

end NonLocalLib.Application.E2.Harnack
