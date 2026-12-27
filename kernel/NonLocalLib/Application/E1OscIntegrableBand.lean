module

public import NonLocalLib.Application.E1OscInward
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# E3 · Local boundedness controlled by L¹ and the tail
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

variable [Nontrivial E]

variable {θ α : ℝ}

def WithFirst (μ : Measure E) (p σ L C : ℝ) :=
  ∀ (Ω : Set E) (K : E → E → ℝ) (u : E → ℝ) (o : E) (R H : ℝ),
    Solution μ Ω p (dim E+σ) L K 0 u → ball o (2*R) ⊆ Ω → 0 < R → 0 < H →
    C * (firstMean μ u o (2*R) + tailSize μ p σ u o (R/2)) ≤ H →
    Band μ p σ u o R H

theorem from_first (μ : Measure E) [μ.IsAddHaarMeasure] (hp : 1 < p)
    (hs : 0 < σ) (hs' : σ < p) (L : ℝ) : ∃ C > (0:ℝ), WithFirst μ p σ L C := by
  have hp' := zero_lt_one.trans hp
  obtain ⟨D₀,Z,h₀⟩ := pick μ hp' hs (cost μ p σ L 1)
  let D := max D₀ 32
  have hD : 32 ≤ D := le_max_right _ _
  have h := h₀.raise hp' (le_max_left D₀ 32)
  obtain ⟨C,hC,hc,ht⟩ := choose_ladder μ hp h.pos Z σ
  have hC' := zero_lt_one.trans_le hC
  refine ⟨C,hC',?_⟩
  intro Ω K u o R H hu hi hR hH hl
  have hA := (mul_le_mul_of_nonneg_left
    (le_add_of_nonneg_right (tail_nn μ p σ u o (half_pos hR))) hC'.le).trans hl
  have hT := (mul_le_mul_of_nonneg_left
    (le_add_of_nonneg_left (first_nn μ u o (2*R))) hC'.le).trans hl
  have hf := start_tail hp hs (half_pos hR) (half_le_self hR.le)
    (by linarith : R ≤ 4*(R/2)) hR hC' ht hu.tail hT
  refine ⟨?_,hf.trans (le_mul_of_one_le_left (by positivity) (allowance_ge _ _ _))⟩
  obtain ⟨A,hA'⟩ := h.coarse hD hp hs hs' hu hi hR
  have hj := jump_gt (dim_pos (E := E)).le hp' h.power
  obtain ⟨n,hn⟩ := (((tendsto_pow_atTop_atTop_of_one_lt hj).atTop_mul_const hH).eventually
    (eventually_ge_atTop A)).exists
  let P := fun i : ℕ => ∀ᵐ x ∂μ.restrict (ball o (inner R i)), |u x| ≤ jump (dim E) p Z ^ i * H
  have hn' : P n := ae_mono (Measure.restrict_mono
    (ball_subset_ball (inner_le hR n)) le_rfl) (hA'.mono (fun _ hx => hx.trans hn))
  have hh : P 0 := Nat.decreasingInduction' (motive := P)
    (fun i _ _ => h.inward hD hp hs hs' hu hi hR hH hC' hc ht hA hT i) (Nat.zero_le n) hn'
  simpa only [P,inner_start,pow_zero,one_mul] using hh

#print axioms from_first

end NonLocalLib.Application.E1.Osc
