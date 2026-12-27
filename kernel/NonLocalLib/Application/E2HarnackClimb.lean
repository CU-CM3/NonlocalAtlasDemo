module

public import NonLocalLib.Application.E2HarnackDescend
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# E2 · Converting the two moment bounds into an essential supremum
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
def High (μ : Measure E) (p σ L P : ℝ) : Prop :=
  ∀ (Ω : Set E) (K : E → E → ℝ) (u : E → ℝ) (o : E) (r H : ℝ),
    Solution μ Ω p (dim E+σ) L K 0 u → ball o (2*r) ⊆ Ω → 0 < r → 0 < H →
    (∫ x in ball o (2*r), |u x|^(p-1) ∂μ) ≤ (2*r)^(dim E) * H^(p-1) →
    (2*r)^σ * outside μ p σ u o (2*r/4) ≤ H^(p-1) →
    ∀ᵐ x ∂μ.restrict (ball o r), |u x| ≤ P*H

theorem high (μ : Measure E) [μ.IsAddHaarMeasure] (hp : 1 < p)
    (hs : 0 < σ) (hs' : σ < p) (L : ℝ) : ∃ P > (0:ℝ), High μ p σ L P := by
  have hp' := zero_lt_one.trans hp
  obtain ⟨D₀,Z,h₀⟩ := pick μ hp' hs (cost μ p σ L 1)
  let D := max D₀ 32
  have hD : 32 ≤ D := le_max_right _ _
  have h := h₀.raise hp' (le_max_left D₀ 32)
  obtain ⟨G,P,hG,hP,hg,hk⟩ := choose_growth hp (dim_pos (E := E)).le h.power
    (unit_pos' μ h.pos p Z)
  have hP' := zero_lt_one.trans_le hP
  refine ⟨P,hP',?_⟩
  intro Ω K u o r H hu hi hr hH hJ hT
  obtain ⟨A,hA⟩ := h.coarse hD hp hs hs' hu hi hr
  obtain ⟨n,hn⟩ := (((tendsto_pow_atTop_atTop_of_one_lt hG).atTop_mul_const
    (mul_pos hP' hH)).eventually (eventually_ge_atTop A)).exists
  let Q := fun i : ℕ => ∀ᵐ x ∂μ.restrict (ball o (inner r i)), |u x| ≤ G^i*(P*H)
  have hn' : Q n := ae_mono (Measure.restrict_mono
    (ball_subset_ball (inner_le hr n)) le_rfl) (hA.mono (fun _ hx => hx.trans hn))
  have hh : Q 0 := Nat.decreasingInduction' (motive := Q)
    (fun i _ _ => descend h hD hp hs hs' hu hi hr hH hG hg hP hk hJ hT i) (Nat.zero_le n) hn'
  simpa only [Q,inner_start,pow_zero,one_mul] using hh

#print axioms high

end NonLocalLib.Application.E2.Harnack
