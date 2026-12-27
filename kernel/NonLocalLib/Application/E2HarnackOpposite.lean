module

public import NonLocalLib.Application.E2HarnackMove
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# E2 · From a low value to both moment estimates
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
def Low (μ : Measure E) (p σ L K : ℝ) : Prop :=
  ∀ (Ω : Set E) (J : E → E → ℝ) (u : E → ℝ) (o : E) (R t h : ℝ),
    Solution μ Ω p (dim E+σ) L J 0 u → ball o R ⊆ Ω → 0 < t → t ≤ R → 0 < h →
    (∀ᵐ x ∂μ.restrict (ball o R), 0 ≤ u x) →
    t^σ * outside μ p σ (minus u) o R ≤ h^(p-1) →
    (¬ ∀ᵐ x ∂μ.restrict (ball o (t/2)), h/2 ≤ u x) →
    (∫ x in ball o t, |u x|^(p-1) ∂μ) ≤ t^(dim E) * (K*h)^(p-1) ∧
    t^σ * outside μ p σ u o (t/4) ≤ (K*h)^(p-1)

theorem low (μ : Measure E) [μ.IsAddHaarMeasure] (hp : 1 < p)
    (hs : 0 < σ) (hs' : σ < p) (L : ℝ) :
    ∃ K > (0:ℝ), Low μ p σ L K := by
  have hg : Integrable (gain p (dim E+σ)) μ :=
    gain_int μ (lt_add_of_pos_right _ hs) (add_lt_add_right hs' _)
  have hT : 0 ≤ liftCost μ p σ := mul_nonneg (by positivity) (reserve_pos _ _ _).le
  obtain ⟨C,_,hc⟩ := tested μ hp hs hs' L hT
  obtain ⟨K,hK,hk⟩ := absorb μ hp σ C
  refine ⟨K,zero_lt_one.trans_le hK,?_⟩
  intro Ω J u o R t H hu hi ht ht' hH hn hb hh
  have hin := (ball_subset_ball ht').trans (show ball o R ⊆ Ω from hi)
  have hv : Solution μ Ω p (dim E+σ) L J 0 (fun x => H-u x) := by
    convert hu.neg.shift hp hg (-H) using 1
    · funext x; simp
    · funext x; ring
  have h₀ : ∀ᵐ x ∂μ.restrict (ball o t), 0 ≤ u x := ae_mono (Measure.restrict_mono (ball_subset_ball ht') le_rfl) hn
  have h₁ := below hp ht ht' hH hg hu hn hb
  have h₂ := hc Ω J _ o t H hv hin ht hH (h₀.mono fun _ hx => sub_le_self _ hx) h₁
    (fun h' => hh (h'.mono fun _ hx => by linarith))
  have h₃ := near hp ht hH (hv.inside _ _ hin) h₀ h₂
  have h₄ := distant hp ht ht' hH hg hu hv hn hb h₂
  obtain ⟨he,hf⟩ := hk t H ht hH
  exact ⟨h₃.trans he, (move hp hs ht hu hin h₃ h₄).trans hf⟩

#print axioms low

end NonLocalLib.Application.E2.Harnack
