module

public import NonLocalLib.Application.E1OscChooseSign
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# E1 · A uniform radius fraction and a positive exponent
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

theorem tiny_power (hθ : 0 < θ) (ha : 0 < A) (he : 0 < ε) :
    ∃ α : ℝ, 0 < α ∧ α < A ∧ 1-ε/4 ≤ θ^α := by
  have ht : Tendsto (fun n : ℕ => 1/((n:ℝ)+1)) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  have hh := (tendsto_const_nhds (x := θ)).rpow ht (Or.inl hθ.ne')
  rw [rpow_zero] at hh
  obtain ⟨n,hn,hg⟩ := ((ht.eventually (gt_mem_nhds ha)).and
    (hh.eventually (lt_mem_nhds (by linarith : 1-ε/4 < 1)))).exists
  exact ⟨1/((n:ℝ)+1),by positivity,hn,le_of_lt hg⟩

structure Fraction (μ : Measure E) (p σ ε θ α : ℝ) : Prop where
  epos : 0 < ε
  emax : ε ≤ 1/2
  pos : 0 < θ
  small : 4*θ ≤ 1
  tail : (4*θ)^σ * allowance μ p σ ≤ ε^(p-1)
  exponent : 0 < α
  cap : α < σ/p
  rate : 1-ε/4 ≤ θ^α

omit [Nontrivial E] [BorelSpace E] [FiniteDimensional ℝ E] in
theorem choose_fraction (μ : Measure E) (hp : 1 < p) (hs : 0 < σ)
    (he : 0 < ε) (he' : ε ≤ 1/2) : ∃ θ α, Fraction μ p σ ε θ α := by
  have ha := zero_lt_one.trans_le (allowance_ge μ p σ)
  obtain ⟨δ,hδ,hδ',hg⟩ := choose_small hs ha (rpow_pos_of_pos he (p-1))
  obtain ⟨α,hα,hα',hr⟩ := tiny_power (by positivity : 0 < δ/4)
    (div_pos hs (zero_lt_one.trans hp)) he
  refine ⟨δ/4,α,he,he',by positivity,by linarith,?_,hα,hα',hr⟩
  rw [show 4*(δ/4) = δ by ring,mul_comm]
  exact hg

omit [Nontrivial E] [BorelSpace E] [FiniteDimensional ℝ E] [μ.IsAddHaarMeasure] in
theorem Fraction.lt_one (h : Fraction μ p σ ε θ α) : θ < 1 := by linarith [h.small]

omit [Nontrivial E] [BorelSpace E] [FiniteDimensional ℝ E] [μ.IsAddHaarMeasure] in
theorem Fraction.rate_le (h : Fraction μ p σ ε θ α) (hb : β ≤ α) :
    1-ε/4 ≤ θ^β :=
  h.rate.trans (rpow_le_rpow_of_exponent_ge h.pos h.lt_one.le hb)

end NonLocalLib.Application.E1.Osc
