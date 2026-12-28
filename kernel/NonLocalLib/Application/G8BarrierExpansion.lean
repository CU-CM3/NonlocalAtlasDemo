module

public import NonLocalLib.Application.G8BarrierJets
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Graph increment and the first and second directional Taylor terms at a sample
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.G8.Barrier
open MeasureTheory Filter Topology Set Metric
open Real
open scoped ENNReal NNReal Classical BigOperators

open Voids
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {z : ℕ → E} {η : ℝ → ℝ} {γ f : E → ℝ} {d n : ℕ} {x y : E}
    {r b A M : ℝ}

variable {p q : E → ℝ}

def correction (p q : E → ℝ) (x y : E) := p (y-x) + q (y-x)/2

theorem increment (h : Jet x f p q r b) (hd : dist y x ≤ 2*r) :
    |(f y-f x) - correction p q x y| ≤ b*(2*r)^3 := by
  rw [dist_eq_norm] at hd
  obtain ⟨g,k,l,hg,hk,h₁,h₂,h₃,hl⟩ := h.along (y-x) hd
  have ha := second (mul_nonneg h.nonneg (pow_nonneg (norm_nonneg _) 3)) h₁ h₂ h₃ hl
  have he : ray x (y-x) 1 = y := by simp [ray]
  have he' : ray x (y-x) 0 = x := by simp [ray]
  rw [Function.comp_apply,he,Function.comp_apply,he',hg,hk] at ha
  rw [correction,show f y-f x - (p (y-x) + q (y-x)/2) =
    f y - (f x + p (y-x) + q (y-x)/2) by ring]
  exact ha.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hd 3) h.nonneg)

/-- The uncapped weights w(x,y) of p. 24. -/
def coeffAt (n d : ℕ) (η : ℝ → ℝ) (r : ℝ) (γ : E → ℝ) (x y : E) :=
  (γ x + γ y) * η (dist y x / r) / (2*n*r^(d+2))

def op (z : ℕ → E) (n d : ℕ) (η : ℝ → ℝ) (r : ℝ) (γ f : E → ℝ) (x : E) :=
  ∑ j ∈ Finset.range n, coeffAt n d η r γ x (z j) * (f (z j)-f x)

def expansion (z : ℕ → E) (n d : ℕ) (η : ℝ → ℝ) (r : ℝ) (γ p q : E → ℝ) (x : E) :=
  ∑ j ∈ Finset.range n, coeffAt n d η r γ x (z j) * correction p q x (z j)

omit [NormedSpace ℝ E] in
theorem cutoff (hη : Profile η) (hr : 0 < r) (h : 2*r < dist y x) :
    coeffAt n d η r γ x y = 0 := by
  rw [coeffAt,hη.vanishes _ ((lt_div_iff₀ hr).mpr h),mul_zero,zero_div]

end NonLocalLib.Application.G8.Barrier
