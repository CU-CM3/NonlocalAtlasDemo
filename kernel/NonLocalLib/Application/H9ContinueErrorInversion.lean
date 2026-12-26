module

public import NonLocalLib.Application.H9ContinueErrorGrid
import all NonLocalLib.Application.H9Generating
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# H9 · From the first grid cell to the last, with arbitrary offset
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.H9Continue
open Complex Finset
open scoped Real

open Set Filter Topology

variable {k m n j : ℕ} {α β ρ τ δ R θ φ r x C : ℝ} {z d : ℂ} {cfl : Prop}

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  {M : Submodule ℂ (E × E)} {A : E →L[ℂ] E} {a : ℝ}

open NonLocalLib.Application.H9Generating

variable {F G : ℂ → E} {u v : ℕ → E} {P : ℂ → E →L[ℂ] E}
  {B : ℕ → E →L[ℂ] E} {f : ℂ → ℂ} {w : ℕ → ℂ} {t : ℝ}

variable {T : ℝ}

theorem Expansion.initial (h : Expansion 0 F u) : F 0 = u 0 := by
  obtain ⟨H,_,he⟩ := h
  simpa [prefixSum] using he 0 (Metric.mem_ball_self zero_lt_one)

variable [CompleteSpace E]

theorem invert_lag (hk : 1 ≤ k) (hτ : 0 < τ) (hT : 0 < T) (hn : T ≤ n*τ)
    (hp : ∀ j, Expansion j P B)
    (hd : τ ≤ T → DifferentiableOn ℂ P (sheet τ T⁻¹ (cutoffRadius τ θ) θ))
    (hg : τ ≤ T → Sector τ T⁻¹ (cutoffRadius τ θ) θ) :
    lagResponse B k n τ T =
    if T < τ then (τ:ℂ)⁻¹ • (((τ:ℂ)^k * shiftedMoment k (offset τ T) 0) • P 0)
    else finiteContour (T-τ*offset τ T) T⁻¹ (cutoffRadius τ θ) θ
       (fun z => ((τ:ℂ)^k * shiftedMoment k (offset τ T) (diskPoint τ z)) •
         P (diskPoint τ z)) := by
  rw [lag_coeff hτ hT hn]
  have hf := shifted_samples hk (offset τ T)
  split
  next h =>
    have ht : (τ:ℂ) ≠ 0 := ofReal_ne_zero.mpr hτ.ne'
    have hz : ⌊T/τ⌋₊ = 0 := Nat.floor_eq_zero.mpr ((div_lt_one hτ).mpr h)
    rw [hz,conv,Finset.Nat.sum_antidiagonal_eq_sum_range_succ
      (fun i j => shiftedSamples k (offset τ T) i • B j),sum_range_one,Nat.sub_zero,
      ← (hf.exp 0).initial,← (hp 0).initial,mul_smul,smul_smul (τ:ℂ)⁻¹]
    rw [show (τ:ℂ)⁻¹ * (τ:ℂ)^k = (τ:ℂ)^(k-1) from by
      calc _ = (τ:ℂ)⁻¹ * ((τ:ℂ) * (τ:ℂ)^(k-1)) := by rw [← pow_succ',Nat.sub_add_cancel hk]
           _ = _ := inv_mul_cancel_left₀ ht _]
  next h =>
    rw [offset_time hτ]
    exact scaled_coeff (hg (not_lt.mp h)) hk hf (hd (not_lt.mp h)) (hp _)

def waveResponse (M : Submodule ℂ (E × E)) (k : ℕ) (τ α : ℝ) :=
  conv (ordinary k τ) (discreteResponse M k τ α)

theorem lag_sub (h : Stable k α cfl β θ) (hm : sectorial M) (hb : a < β)
    (hs : smallStep M α cfl a τ) (hτ : 0 < τ) (hT : 0 < T) (hn : T ≤ n*τ) :
    lagResponse (discreteResponse M k τ α) k n τ T =
      numericalPulse M k α θ τ T (offset τ T) := by
  have hg := h.admissible hm hb hs (h.grid hτ le_rfl)
  exact invert_lag h.order hτ hT hn (discreteResponse.expansion hg)
    (fun ht => (h.admissible hm hb hs (h.grid hτ ht)).holomorphic) (h.grid hτ)

theorem lag_wave (h : Stable k α cfl β θ) (hm : sectorial M) (hb : a < β)
    (hs : smallStep M α cfl a τ) (hτ : 0 < τ) (hT : 0 < T) (hn : T ≤ n*τ) :
    lagResponse (waveResponse M k τ α) k n τ T =
      numericalWave M k α θ τ T (offset τ T) := by
  have hg := h.admissible hm hb hs (h.grid hτ le_rfl)
  have he := invert_lag h.order hτ hT hn
    (fun j => (ordinary_expansion k τ j).product (discreteResponse.expansion hg j))
    (fun ht => (symbol_diff k τ).differentiableOn.smul
      (h.admissible hm hb hs (h.grid hτ ht)).holomorphic)
    (h.grid hτ (t := T))
  rw [waveResponse,he]
  unfold numericalWave firstWave firstImpulse waveImpulse shiftedDiscrete discreteMode
  simp only [smul_comm (symbol k τ _)]

#print axioms lag_sub
#print axioms lag_wave

end NonLocalLib.Application.H9Continue
