module

public import NonLocalLib.Application.E4BoundInitial
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# E4 · Passing from the three terms to an upper bound without slack
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.E4.Bound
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

def dataSize (N p σ b F R : ℝ) := (R^(σ-N*b)*F)^((p-1)⁻¹)

def size (μ : Measure E) (p σ b F τ : ℝ) (u : E → ℝ) (o : E) (R : ℝ) :=
  average μ p u o R + tailSize μ p σ u o (τ*R) + dataSize (dim E) p σ b F R

theorem remove_slack {X : Type*} [MeasurableSpace X] {ν : Measure X} {u : X → ℝ}
    (h : ∀ ε : ℝ, 0 < ε → ∀ᵐ x ∂ν, u x ≤ A + ε) : ∀ᵐ x ∂ν, u x ≤ A := by
  have he : ∀ᵐ x ∂ν, ∀ n : ℕ, u x ≤ A+1/((n:ℝ)+1) :=
    ae_all_iff.mpr fun _ => h _ (by positivity)
  have hl := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_add A
  rw [add_zero] at hl
  filter_upwards [he] with x hx using ge_of_tendsto' hl hx

theorem one_side [Nontrivial E] (hp : 1 < p) (hs : 0 < σ) (hs' : σ < p)
    (hb : b ≤ 1) (hg : dim E*b < σ)
    (hD : 2 ≤ D) (hD' : 4/(1-τ) ≤ D) (hZ : 1 ≤ Z)
    (hscl : ∀ d, D ≤ d → Works μ p σ b τ Z d)
    (hR : 0 < R) (hτ : 0 < τ) (hτ' : τ < 1) (hin : ball o R ⊆ Ω)
    (hu : Dirichlet μ Ω Ω' p (dim E+σ) f u)
    (hf : Source (μ.restrict (ball o R)) b F f)
    (hC : 1 ≤ C) (hc : 2*(D^Z)^(dim E)*D^p ≤ C^p) :
    ∀ᵐ x ∂μ.restrict (ball o (τ*R)), u x ≤ C*size μ p σ b F τ u o R := by
  apply remove_slack
  intro ε hε
  have h₁ := avg_nn μ p u o R
  have h₂ := tail_nn μ p σ u o (mul_pos hτ hR)
  have h₃ : 0 ≤ R^(σ-dim E*b)*F := mul_nonneg (by positivity) hf.nonneg
  have h₄ : 0 ≤ dataSize (dim E) p σ b F R := rpow_nonneg h₃ _
  let H := C * size μ p σ b F τ u o R + ε
  have hn : 0 ≤ size μ p σ b F τ u o R := add_nonneg (add_nonneg h₁ h₂) h₄
  have hC' := zero_lt_one.trans_le hC
  have hH : 0 < H := add_pos_of_nonneg_of_pos (mul_nonneg hC'.le hn) hε
  have h₅ : size μ p σ b F τ u o R ≤ H :=
    (le_mul_of_one_le_left hn hC).trans (le_add_of_nonneg_right hε.le)
  have h₆ : dataSize (dim E) p σ b F R ≤ H :=
    (le_add_of_nonneg_left (add_nonneg h₁ h₂)).trans h₅
  have hF := rpow_le_rpow h₄ h₆ (sub_pos.mpr hp).le
  rw [dataSize, rpow_inv_rpow h₃ (sub_pos.mpr hp).ne'] at hF
  have hT := ((le_add_of_nonneg_left h₁).trans
    (le_add_of_nonneg_right h₄)).trans h₅
  have hm : C * average μ p u o R ≤ H := (mul_le_mul_of_nonneg_left
    ((le_add_of_nonneg_right h₂).trans (le_add_of_nonneg_right h₄)) hC'.le).trans
    (le_add_of_nonneg_right hε.le)
  have hd := zero_lt_one.trans_le (one_le_two.trans hD)
  have hp' := zero_lt_one.trans hp
  exact upper_from_initial hp hs hs' hb hg hD hD' hZ hscl hR hτ hτ' hin hu hf hH hT hF
    ((moment_le_full hp' (floor_nn hH hD) (rad_le hτ' hR hd hD')
      (restrict_space hu.localSpace (hin.trans hu.incl))).trans (start_bound hp' hR hH hd hC' hc hm))

end NonLocalLib.Application.E4.Bound
