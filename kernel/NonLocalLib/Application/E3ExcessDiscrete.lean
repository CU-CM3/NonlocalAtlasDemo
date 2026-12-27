module

public import NonLocalLib.Application.E3ExcessStart
public import NonLocalLib.Application.E3ExcessExit
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# E3 · Retain exterior control at every geometric scale
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.E3.Excess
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

variable {Φ : ℝ → ℝ}
open E3Signed

open E1.Osc
variable {I J₀ t₀ d₀ h₀ b₀ : ℝ}

theorem geometric (h : Family μ p σ L θ α C)
    (hu : Solution μ Ω p (dim E+σ) L K₀ 0 u) (hi : ball o R ⊆ Ω)
    (hR : 0 < R) (hH : 0 < H) (hb : Band μ p σ (delta u c) o R H)
    (hD : 1 ≤ D) (hd : allowance μ p σ ≤ D^(p-1)) (i : ℕ) :
    ∃ k, Control μ p σ (delta u k) o (θ^i * R) (D*((θ^i)^α*H)) := by
  have hg : Integrable (gain p (dim E+σ)) μ :=
    gain_int μ (lt_add_of_pos_right _ h.order) (add_lt_add_right h.upper _)
  have hv : Solution μ Ω p (dim E+σ) L K₀ 0 (delta u c) := hu.shift h.exp hg c
  obtain ⟨M,_,hm⟩ := h.zero
  obtain ⟨z,hb'⟩ := hm.iterate h.exp h.order h.upper h.pos h.contraction le_rfl
    (hom_rate h.exp h.cap h.power) hv hi hR hH hb (null_source _ _)
    (by rw [mul_zero];positivity) i
  have ht := h.pos
  refine ⟨c+z,exit_band (by positivity) (by positivity) hD hd ?_⟩
  change Band μ p σ (fun x => u x-(c+z)) o (θ^i*R) ((θ^i)^α*H)
  simpa only [delta,sub_sub] using hb'

theorem scale_selection (hθ : 0 < θ) (hθ' : θ < 1) (hα : 0 < α)
    (hR : 0 < R) (hr : 0 < r) (hr' : r ≤ R) :
    ∃ i : ℕ, r ≤ θ^i*R ∧ θ^i*R ≤ R ∧ θ^i*R ≤ θ⁻¹*r ∧
      (θ^i)^α ≤ θ^(-α)*(r/R)^α := by
  obtain ⟨i,h₀,h₁⟩ := exists_nat_pow_near_of_lt_one
    (div_pos hr hR) ((div_le_one hR).mpr hr') hθ hθ'
  have hle := (lt_div_iff₀ hR).mp h₀
  rw [pow_succ',mul_assoc] at hle
  refine ⟨i,(div_le_iff₀ hR).mp h₁,
    mul_le_of_le_one_left hR.le (pow_le_one₀ hθ.le hθ'.le),
    (le_inv_mul_iff₀ hθ).mpr hle.le,?_⟩
  rw [rpow_neg hθ.le,le_inv_mul_iff₀ (rpow_pos_of_pos hθ _),← mul_rpow hθ.le (by positivity),
    ← pow_succ']
  exact rpow_le_rpow (by positivity) h₀.le hα.le

end NonLocalLib.Application.E3.Excess
