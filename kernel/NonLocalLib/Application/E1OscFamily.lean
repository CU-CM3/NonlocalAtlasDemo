module

public import NonLocalLib.Application.E1OscInitial
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# E1 · A single choice of parameters for all homogeneous data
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

structure Family (μ : Measure E) (p σ L θ α C : ℝ) : Prop where
  exp : 1 < p
  order : 0 < σ
  upper : σ < p
  pos : 0 < θ
  contraction : θ < 1
  power : 0 < α
  cap : α < σ/p
  const_pos : 0 < C
  initial : Initial μ p σ L C
  rates : Rates μ p σ L θ α

theorem choose_family (μ : Measure E) [μ.IsAddHaarMeasure] (hp : 1 < p)
    (hs : 0 < σ) (hs' : σ < p) (hL : 0 ≤ L) :
    ∃ θ α C : ℝ, Family μ p σ L θ α C := by
  obtain ⟨θ,α,hθ,hθ',hα,hα',h⟩ := uniform μ hp hs hs' hL
  obtain ⟨C,hC,hc⟩ := first_band μ hp hs hs' L
  exact ⟨θ,α,C,hp,hs,hs',hθ,hθ',hα,hα',hC,hc,h⟩

omit [BorelSpace E] [Nontrivial E] [FiniteDimensional ℝ E] [μ.IsAddHaarMeasure] in
theorem Family.zero (hc : Family μ p σ L θ α C) :
    ∃ M : ℝ, 0 < M ∧ Step μ p σ L θ α 0 M :=
  hc.rates 0 le_rfl zero_le_one (by simpa using hc.order)

omit [BorelSpace E] [Nontrivial E] [FiniteDimensional ℝ E] [μ.IsAddHaarMeasure] in
theorem Family.exists_band (hc : Family μ p σ L θ α C)
    (hu : Solution μ Ω p (dim E+σ) L K₀ 0 u)
    (hin : ball o (2*R) ⊆ Ω) (hR : 0 < R) :
    ∃ H > (0:ℝ), Band μ p σ u o R H := by
  let A := C*(average μ p u o (2*R)+tailSize μ p σ u o R)
  have h : 0 < max 1 A := zero_lt_one.trans_le (le_max_left _ _)
  exact ⟨_,h,hc.initial Ω K₀ u o R R _ hu hin hR (half_le_self hR.le) le_rfl h
    (le_max_right _ _)⟩

theorem Family.at_point (hc : Family μ p σ L θ α C)
    (hu : Solution μ Ω p (dim E+σ) L K₀ 0 u)
    (hin : ball o (2*R) ⊆ Ω) (hR : 0 < R) (he : 0 < ε) :
    ∃ r > (0:ℝ), RangeAt μ u o r ε := by
  obtain ⟨H,hH,hB⟩ := hc.exists_band hu hin hR
  obtain ⟨M,_,h⟩ := hc.zero
  have hi : ball o R ⊆ Ω := (ball_subset_ball (by linarith : R ≤ 2*R)).trans hin
  exact h.small_range hc.exp hc.order hc.upper hc.pos hc.contraction le_rfl
    (hom_rate hc.exp hc.cap hc.power) hu hi hR hH hB (null_source _ _)
    (by rw [mul_zero];positivity) hc.power he

theorem remove_height (hA : 0 ≤ A) (h : ∀ H : ℝ, 0 < H → A ≤ H → Y ≤ K*H) : Y ≤ K*A := by
  have hh := ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_add A).const_mul K
  rw [add_zero] at hh
  exact ge_of_tendsto' hh (fun i => h _ (by positivity) (le_add_of_nonneg_right (by positivity)))

def factor (θ α C : ℝ) := 2*θ^(-α)*C

theorem Family.decay (hc : Family μ p σ L θ α C)
    (hu : Solution μ Ω p (dim E+σ) L K₀ 0 u)
    (hin : ball o (2*R) ⊆ Ω) (hR : 0 < R)
    (hr : 0 < r) (hr' : r ≤ R) (hρ : R/2 ≤ ρ) (hρ' : ρ ≤ R)
    (hx : x ∈ ball o r) (hy : y ∈ ball o r) :
    |precise μ u x-precise μ u y| ≤ factor θ α C * (r/R)^α *
      (average μ p u o (2*R) + tailSize μ p σ u o ρ) := by
  have ht := tail_nn μ p σ u o ((half_pos hR).trans_le hρ)
  have hm := avg_nn μ p u o (2*R)
  obtain ⟨_,_,h⟩ := hc.zero
  have hi : ball o R ⊆ Ω := (ball_subset_ball (by linarith : R ≤ 2*R)).trans hin
  have he := remove_height (mul_nonneg hc.const_pos.le (add_nonneg hm ht))
    (Y := |precise μ u x-precise μ u y|) (K := 2*θ^(-α)*(r/R)^α)
  refine le_trans (he ?_) (le_of_eq (by unfold factor; ring))
  intro H hH h₀
  have hB := hc.initial Ω K₀ u o R ρ H hu hin hR hρ hρ' hH h₀
  exact ((hB.both h hc.pos hc.contraction hc.power hc.cap hc.exp hc.order hc.upper hu hi
    hR hH hr hr').points hx hy).trans_eq (by ring)

#print axioms Family.decay

end NonLocalLib.Application.E1.Osc
