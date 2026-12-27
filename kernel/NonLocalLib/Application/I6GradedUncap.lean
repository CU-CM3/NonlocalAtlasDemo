module

public import NonLocalLib.Application.I6GradedAdjointBound
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Removing a spectral cutoff without knowing the energy norm in advance
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.I6.Graded
open MeasureTheory Filter Topology Set Metric
open scoped ENNReal NNReal RealInnerProductSpace

open NonLocalLib.Kernel.Extension
variable {s m a b y : ℝ}
variable {Y : ℝ}
variable {M k : ℕ} {γ : ℝ}
variable {H F E : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]

namespace Base
variable (B : Base H F)


variable {B} {p y : H} {C D E₀ : ℝ}

theorem uncap (y : H) (p : H) (C D E₀ : ℝ)
    (initial : ∀ M : ℝ, 0 ≤ M → ∀ S, B.capped S M y ≤
      2*C + D * (B.capped S M p + M*B.remainderSq S p))
    (absorb : ∀ M : ℝ, 0 ≤ M → ∀ S, D * B.capped S M p ≤ B.capped S M y/2 + E₀) :
    B.sob 1 y (Real.sqrt (4*C + 2*E₀)) := by
  refine ⟨Real.sqrt_nonneg _,fun S => ?_⟩
  let M := ∑ i ∈ S, B.e i
  have hm : 0 ≤ M := Finset.sum_nonneg (fun i _ => (B.e_pos i).le)
  have hq : (∑ i ∈ S, (B.e i)^(1:ℝ) * ⟪B.basis i,y⟫^2) = B.capped S M y := by
    apply Finset.sum_congr rfl
    intro i hi
    have hl : B.e i ≤ M := Finset.single_le_sum (fun j _ => (B.e_pos j).le) hi
    rw [min_eq_left hl,Real.rpow_one]
    rfl
  rw [hq]
  have hn : 4*C+2*E₀ ≤ (Real.sqrt (4*C+2*E₀))^2 := by
    rcases le_total 0 (4*C+2*E₀) with hn|hn
    · rw [Real.sq_sqrt hn]
    exact hn.trans (sq_nonneg _)
  apply le_trans _ hn
  have lim : Tendsto (fun T => 4*C + 2*E₀ + 2*D*M*B.remainderSq T p)
      atTop (𝓝 (4*C + 2*E₀)) := by
    have h := (tendsto_const_nhds (x:=4*C+2*E₀)).add
      ((tendsto_const_nhds (x:=2*D*M)).mul (B.remainder_limit p))
    rw [mul_zero,add_zero] at h
    exact h
  apply ge_of_tendsto lim
  filter_upwards [eventually_ge_atTop S] with T hT
  have h₁ := B.capped_mono hT hm y
  have h₂ := initial M hm T
  have h₃ := absorb M hm T
  linarith only [h₁,h₂,h₃]

theorem Clips.capped {K : Set H} {μ : ℝ} {z z₀ : H}
    (P : B.Clips K μ z₀ C) (hμ : 0 < μ) (hz : z ∈ K)
    (h : ∀ x ∈ K, 0 ≤ ⟪μ • z + p,x-z⟫)
    (M : ℝ) (hm : 0 ≤ M) (S : Finset ℕ) :
    B.capped S M (z-z₀) ≤
      2*C + clipFactor μ C * (B.capped S M p + M*B.remainderSq S p) := by
  have h₁ := P.comparison hμ hz h hm S (B.series S (B.cutoff M p))
  rwa [B.capped_approximation] at h₁

end Base

end NonLocalLib.Application.I6.Graded
