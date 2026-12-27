module

public import NonLocalLib.Application.I6GradedAdjointCap
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Uniform estimates of the capped adjoint series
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

variable {B : Base H F}

namespace Slab
variable (D : Slab B E s Y) [CompleteSpace H] [CompleteSpace E]
    {M₀ J₀ : ℝ}


def fixed (s c J X R T : ℝ) :=
  lowPrice s c J * X^2 + offsetPrice s c J * R^2 + desiredPrice s c J * T^2

theorem price_nn {c : ℝ} (s : ℝ) (hc : 0 < c) (hj : 0 < J₀) :
    0 ≤ lowPrice s c J₀ ∧ 0 ≤ offsetPrice s c J₀ ∧ 0 ≤ desiredPrice s c J₀ := by
  unfold lowPrice cutoffSize offsetPrice desiredPrice
  exact ⟨by positivity,by positivity,by positivity⟩

theorem adjoint_capped (hj : 0 < J₀) (hm : 0 ≤ M₀) (S : Finset ℕ)
    (z : H) {z₀ u : H} {R T : ℝ} (hz : B.sob (1-s) z₀ R) (hu : B.sob (1-s) u T) :
    let p := Mesh.state D.J (Mesh.state D.J z-u)
    J₀ * B.capped S M₀ p ≤
      B.capped S M₀ (z-z₀)/2 + fixed s B.c J₀ ‖z-z₀‖ R T := by
  obtain ⟨h₁,h₂,h₃⟩ := price_nn s B.pos hj
  have h := Finset.sum_le_sum (s:=S) (fun i _ => D.adjoint_mode hj hm z z₀ u i)
  simp only [Finset.sum_add_distrib,← Finset.mul_sum,← Finset.sum_div] at h
  apply h.trans
  have hl := (B.at_zero (z-z₀)).2 S
  simp only [Real.rpow_zero,one_mul] at hl
  have hl' := mul_le_mul_of_nonneg_left hl h₁
  have hm' := mul_le_mul_of_nonneg_left (hz.2 S) h₂
  have hn' := mul_le_mul_of_nonneg_left (hu.2 S) h₃
  unfold fixed Base.capped
  simp only [Base.coeff]
  linarith only [hl',hm',hn']

end Slab

end NonLocalLib.Application.I6.Graded
