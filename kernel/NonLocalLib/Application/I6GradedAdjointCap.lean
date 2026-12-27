module

public import NonLocalLib.Application.I6GradedAbsorb
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Spectral stability of the adjoint under a movable cutoff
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


def offsetPrice (s c J : ℝ) := 4*J * (1/(c^2)^s)^3

def desiredPrice (s c J : ℝ) := 2*J * (1/(c^2)^s)

theorem scalar_adjoint {c m v : ℝ} (hs : 0 < s) (hc : 0 < c) (h : c^2 ≤ m)
    (hj : 0 < J₀) (hm : 0 ≤ M₀) (hn : 0 ≤ v) (hv : v ≤ 1/m^s) (x z u : ℝ) :
    J₀ * (min m M₀ * (v*(v*x-u))^2) ≤
      min m M₀ * (x-z)^2 / 2 + lowPrice s c J₀ * (x-z)^2 +
      offsetPrice s c J₀ * (m^(1-s) * z^2) + desiredPrice s c J₀ * (m^(1-s)*u^2) := by
  have ht := le_min ((sq_pos_of_pos hc).trans_le h).le hm
  have hb : (v*(v*x-u))^2 ≤ 4*v^4*(x-z)^2 + 4*v^4*z^2 + 2*v^2*u^2 := by
    nlinarith only [sq_nonneg (v^2*x+v*u),sq_nonneg (v^2*(x-2*z))]
  have h₁ := mul_le_mul_of_nonneg_right (absorb hs hc h hj hm hn hv) (sq_nonneg (x-z))
  have h₂ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
    (smooth_mode (M:=M₀) hs hc h hn hv).2 (sq_nonneg z)) (by positivity : 0 ≤ 4*J₀)
  have h₃ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
    (smooth_mode (M:=M₀) hs hc h hn hv).1 (sq_nonneg u)) (by positivity : 0 ≤ 2*J₀)
  apply (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hb ht) hj.le).trans
  unfold offsetPrice desiredPrice
  linarith only [h₁,h₂,h₃]

theorem adjoint_mode (hj : 0 < J₀) (hm : 0 ≤ M₀) (z z₀ u : H) (i : ℕ) :
    let p := Mesh.state D.J (Mesh.state D.J z-u)
    J₀ * (min (B.e i) M₀ * (B.coeff p i)^2) ≤
      min (B.e i) M₀ * (B.coeff (z-z₀) i)^2 / 2 + lowPrice s B.c J₀ * (B.coeff (z-z₀) i)^2 +
        offsetPrice s B.c J₀ * ((B.e i)^(1-s) * (B.coeff z₀ i)^2) +
        desiredPrice s B.c J₀ * ((B.e i)^(1-s) * (B.coeff u i)^2) := by
  simp only [Mesh.state,ContinuousLinearMap.comp_apply,Base.coeff,D.coefficient,inner_sub_right]
  exact scalar_adjoint D.order.1 B.pos (B.low i) hj hm
    (value_nonneg D.order (B.e_pos i) (left_mem_Icc.mpr D.height.le))
    (bottom_upper D.order (B.e_pos i) D.height) _ _ _

end Slab

end NonLocalLib.Application.I6.Graded
