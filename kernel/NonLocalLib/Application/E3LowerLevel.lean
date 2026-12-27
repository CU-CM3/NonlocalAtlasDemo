module

public import NonLocalLib.Application.E3LowerSmall
public import NonLocalLib.Application.E3LowerRegions
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# E3 · Bound the opposite moment through a lower-level test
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

open E1.Osc E3.Excess
variable {I J₀ t₀ d₀ h₀ b₀ : ℝ}

open E2.Harnack
theorem sub_product (hp : 1 < p) (hs : 0 < σ) (hs' : σ < p)
    (hu : Solution μ Ω p (dim E+σ) L K₀ f u) (hf₀ : ∀ x, f x ≤ 0) (hi : ball o R ⊆ Ω)
    (hR : 0 < R) (hh : 0 < h) (htop : ∀ᵐ x ∂μ.restrict (ball o R), u x ≤ h)
    (hT : R^σ * outer μ p σ u o R ≤ T₀*h^(p-1)) :
    (2:ℝ)^(-(dim E+σ)) * negativeMoment μ p σ u o R *
        moment μ (ball o ((3/4)*R)) p 0 u ≤
      cost8 μ p σ L T₀ * R^(dim E) * h^p * h^(p-1) := by
  let _ := finite_ball μ o R
  let φ := hat o R (R/8)
  let w := weight p u φ
  have hg : 0 < R/8 := by positivity
  have hc := ramp o R hg
  have ha : 0 ≤ dim E+σ := add_nonneg (Nat.cast_nonneg _) hs.le
  have hgain : Integrable (gain p (dim E+σ)) μ :=
    gain_int μ (lt_add_of_pos_right _ hs) (add_lt_add_right hs' _)
  have hw : Integrable w (μ.restrict (ball o R)) :=
    space_integrable (test_space hp le_rfl hg hc (hu.inside _ _ hi) hgain).2 hp
  have h₁ := three_quarters hp hh hR hc htop hw
  have h₂ := sub_regions hp ha hR hu hf₀ hi hgain hc hw
  have hp' := zero_lt_one.trans hp
  have hn : ∀ x, 0 ≤ w x := weight_nn p u hc.pos
  have hle : ∀ᵐ x ∂μ.restrict (ball o R), w x ≤ h :=
    htop.mono fun _ hx => mult_le hp' hh hc hx
  have h₃ := test_cost hp (zero_le_one.trans hu.contrast) hR hh
    (integral_nonneg (trunc_pos _ _ _)) (moment_top hp' hh hR htop)
    (height_bound hn hR hle) (outer_nn _ _ _ _ _ _) hT
  have he := h₂.trans h₃
  refine (mul_le_mul_of_nonneg_left h₁
    (mul_nonneg (by positivity) (negative_nn μ p σ u o hR))).trans ?_
  rw [mul_comm (h^(p-1)) _,← mul_assoc]
  exact mul_le_mul_of_nonneg_right he (by positivity)

def SubTested (μ : Measure E) (p σ L T C : ℝ) : Prop :=
  ∀ (Ω : Set E) (K : E → E → ℝ) (u f : E → ℝ) (o : E) (R h : ℝ),
    Solution μ Ω p (dim E+σ) L K f u → (∀ x, f x ≤ 0) → ball o R ⊆ Ω → 0 < R → 0 < h →
    (∀ᵐ x ∂μ.restrict (ball o R), u x ≤ h) →
    R^σ * outer μ p σ u o (R/4) ≤ T*h^(p-1) →
    (¬ ∀ᵐ x ∂μ.restrict (ball o (R/2)), u x ≤ h/2) →
    negativeMoment μ p σ u o R ≤ C*h^(p-1)

theorem sub_tested (μ : Measure E) [μ.IsAddHaarMeasure] (hp : 1 < p)
    (hs : 0 < σ) (hs' : σ < p) (L : ℝ) (hT : 0 ≤ T₀) :
    ∃ C > (0:ℝ), SubTested μ p σ L T₀ C := by
  obtain ⟨l,hl,h⟩ := sub_entry μ hp hs hs' L hT
  let A := (2:ℝ)^(-(dim E+σ))
  have hA : 0 < A := by unfold A;positivity
  let C := max 1 (cost8 μ p σ L T₀ / (A*l))
  have hC : 0 < C := zero_lt_one.trans_le (le_max_left _ _)
  have hc : cost8 μ p σ L T₀ ≤ C*(A*l) := (div_le_iff₀ (mul_pos hA hl)).mp (le_max_right _ _)
  refine ⟨C,hC,?_⟩
  intro Ω K u f o R H hu hf₀ hi hR hH htop ht hh
  have h₀ := outer_mono hp hu o (by positivity : 0 < R/4) (by linarith : R/4 ≤ R)
  have h₁ := sub_product hp hs hs' hu hf₀ hi hR hH htop
    ((mul_le_mul_of_nonneg_left h₀ (by positivity)).trans ht)
  have h₂ := (lt_of_not_ge (mt (h Ω K u f o R H hu hf₀ hi hR hH ht) hh)).le
  have h₃ := (mul_le_mul_of_nonneg_left h₂
    (mul_nonneg hA.le (negative_nn μ p σ u o hR))).trans h₁
  have h₄ := mul_le_mul_of_nonneg_right hc
    (by positivity : 0 ≤ R^(dim E)*H^p*H^(p-1))
  apply le_of_mul_le_mul_right _ (by positivity : 0 < A*l*R^(dim E)*H^p)
  linarith only [h₃,h₄]

end NonLocalLib.Application.E3.Lower
