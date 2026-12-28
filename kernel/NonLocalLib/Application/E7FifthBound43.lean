module

public import NonLocalLib.Application.E7FifthRegularized32
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# E7 · A common entropy envelope at an exponential endpoint

Caffarelli and Vázquez, arXiv:1001.0410v2 (2010), pp. 9–12.
The lower side of the logarithm only costs two square roots of the
density. The regularization correction costs at most the density.
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.E7Fifth
open MeasureTheory Filter Topology Set Metric Module Real
open E12Energy
open scoped NNReal ENNReal RealInnerProductSpace

namespace Entropy
open Dissipation E6Continue.Spectral E7Entropy

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] [Nontrivial E]
    {a b c d k s r T t A B C L D M η δ μ α β : ℝ}
    {x y z e : E} {u : E → ℝ} {U : ℝ → E → ℝ}

variable {H h g W : ℝ → ℝ} {v A₀ J P : E → ℝ} {G : E → E} {w : Waves E}

theorem negative_log {x : ℝ} (hx : 0 ≤ x) : -(x * log x) ≤ 2*√x := by
  rcases hx.eq_or_lt with h|h
  · simp [← h]
  have hs := Real.sqrt_pos_of_pos h
  have he := Real.log_le_sub_one_of_pos (inv_pos.mpr hs)
  rw [Real.log_inv,Real.log_sqrt hx] at he
  have hm : x*(√x)⁻¹ = √x := by
    rw [← div_eq_mul_inv,div_eq_iff hs.ne']
    exact (Real.mul_self_sqrt hx).symm
  have hp := mul_le_mul_of_nonneg_left he hx
  rw [mul_sub,hm] at hp
  linarith only [hp,h]

theorem entropy_bound {x : ℝ} (hx : x ∈ Icc (0:ℝ) A)
    (hm : 0 < μ) (hm' : μ ≤ 1) :
    ‖entropy μ x‖ ≤ (A+1)*x + 2*√x := by
  have h := hx.1
  have he := mobilities hm hx.1
  have hl : -(x * log (x+μ)) ≤ 2*√x := by
    rcases h.eq_or_lt with h|h
    · simp [← h]
    exact (neg_le_neg (mul_le_mul_of_nonneg_left
      (log_le_log h (le_add_of_nonneg_right hm.le)) h.le)).trans (negative_log h.le)
  have hu := log_le_sub_one_of_pos (add_pos_of_nonneg_of_pos hx.1 hm)
  have ha := hx.1.trans hx.2
  rw [Real.norm_eq_abs,abs_le,he.1]
  constructor
  · linarith only [hl,he.2.2.2.1,mul_nonneg (by positivity : 0 ≤ A+1) hx.1]
  have hh : log (x+μ) ≤ A := by linarith only [hu,hx.2,hm']
  linarith only [mul_le_mul_of_nonneg_left hh hx.1,he.2.2.2.2,Real.sqrt_nonneg x]

def expBound (A a : ℝ) (x : E) := A * Real.exp (-a*‖x‖)

def majorant (A a : ℝ) (x : E) :=
  ((A+1)*A) * Real.exp (-a*‖x‖) + (2*√A)*Real.exp (-(a/2)*‖x‖)

theorem majorant_int (A : ℝ) (ha : 0 < a) : Integrable (majorant (E:=E) A a) :=
  ((exponential_int E ha).const_mul _).add
    ((exponential_int E (half_pos ha)).const_mul _)

omit [Nontrivial E] [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]
  [InnerProductSpace ℝ E] in
theorem bound_at (hA : 0 < A) (ha : 0 < a)
    (hm : 0 < μ) (hm' : μ ≤ 1) (hx : 0 ≤ u x) (hb : u x ≤ expBound A a x) :
    ‖entropy μ (u x)‖ ≤ majorant A a x := by
  have he : expBound A a x ≤ A :=
    mul_le_of_le_one_right hA.le (Real.exp_le_one_iff.mpr
      (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr ha.le) (norm_nonneg _)))
  apply (entropy_bound ⟨hx,hb.trans he⟩ hm hm').trans
  apply (add_le_add (mul_le_mul_of_nonneg_left hb (by positivity : 0 ≤ A+1))
    (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hb) (by norm_num : (0:ℝ) ≤ 2))).trans_eq
  rw [expBound,Real.sqrt_mul hA.le,show √(exp (-a*‖x‖)) = exp (-(a/2)*‖x‖) by
    rw [show -a*‖x‖ = -(a/2)*‖x‖ + -(a/2)*‖x‖ by ring,Real.exp_add,
      ← sq,Real.sqrt_sq (Real.exp_pos _).le]]
  unfold majorant
  ring

end Entropy

end NonLocalLib.Application.E7Fifth
