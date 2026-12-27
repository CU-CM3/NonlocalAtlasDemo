module

public import NonLocalLib.Application.E3LowerBudget
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# E3 · Smallness condition on the positive part of a subsolution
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
def SubEntry (μ : Measure E) (p σ L T l : ℝ) : Prop :=
  ∀ (Ω : Set E) (K : E → E → ℝ) (u f : E → ℝ) (o : E) (R h : ℝ),
    Solution μ Ω p (dim E+σ) L K f u → (∀ x, f x ≤ 0) → ball o R ⊆ Ω → 0 < R → 0 < h →
    R^σ * outer μ p σ u o (R/4) ≤ T*h^(p-1) →
    moment μ (ball o ((3/4)*R)) p 0 u ≤ l * R^(dim E) * h^p →
    ∀ᵐ x ∂μ.restrict (ball o (R/2)), u x ≤ h/2

theorem sub_entry (μ : Measure E) [μ.IsAddHaarMeasure] (hp : 1 < p)
    (hs : 0 < σ) (hs' : σ < p) (L : ℝ) (hT : 0 ≤ T₀) :
    ∃ l > (0:ℝ), SubEntry μ p σ L T₀ l := by
  have hp' := zero_lt_one.trans hp
  let T' := T₀ * 2^(p-1)
  have ht' : 0 ≤ T' := by unfold T';positivity
  obtain ⟨D₀,Z,h₀⟩ := pick μ hp' hs (cost μ p σ L T')
  let D := max D₀ 12
  have h := h₀.raise hp' (le_max_left D₀ 12)
  have hD : 4/(1-(2:ℝ)/3) ≤ D := by norm_num;exact le_max_right _ _
  have hg : dim E*0 < σ := by simpa using hs
  obtain ⟨P,_,hf⟩ := h.forcing hp zero_le_one hg
  have hv := unit_pos' μ h.pos p Z
  refine ⟨unit μ p Z D*(3/4:ℝ)^(dim E)*(1/2:ℝ)^p,by unfold D;positivity,?_⟩
  intro Ω K u f o R H hu hf₀ hi hR hH ht hj
  let r := (3/4)*R
  have hr : 0 < r := by unfold r;positivity
  have hr' : r ≤ R := by unfold r;linarith
  have hin := (ball_subset_ball hr').trans hi
  have h₁ := outer_mono hp hu o (by positivity : 0 < R/4)
    (by unfold r;linarith : R/4 ≤ r/2)
  have h₂ : r^σ * outer μ p σ u o (r/2) ≤ T'*(H/2)^(p-1) := by
    refine (mul_le_mul (rpow_le_rpow hr.le hr' hs.le) h₁
      (outer_nn _ _ _ _ _ _) (by positivity)).trans (ht.trans_eq ?_)
    unfold T'
    rw [mul_assoc,← mul_rpow (by norm_num : (0:ℝ) ≤ 2) (by positivity),show 2*(H/2) = H by ring]
  have h₃ : moment μ (ball o r) p 0 u ≤ unit μ p Z D * r^(dim E) * (H/2)^p := by
    refine hj.trans_eq ?_
    unfold r
    rw [mul_rpow (by norm_num : (0:ℝ) ≤ 3/4) hR.le,
      show H/2 = 1/2*H by ring,mul_rpow (by norm_num : (0:ℝ) ≤ 1/2) hH.le]
    ring
  have hc := sub_budget hu hf₀ hp hs hs' hin hr (half_pos hH) h₂
  have he := h.integrate hp hs hs' zero_le_one hg
    (cost_nn μ hp' σ (zero_le_one.trans hu.contrast) ht') hr (half_pos hH)
    (hu.inside o r hin) hc measurable_const (null_source _ _) (by norm_num : (1:ℝ)/2 ≤ 2/3)
    (by norm_num) hD (hf r (H/2) 0 hr (half_pos hH) le_rfl (by rw [mul_zero];positivity)) h₃
  rwa [show 2/3*r = R/2 by unfold r;ring] at he

end NonLocalLib.Application.E3.Lower
