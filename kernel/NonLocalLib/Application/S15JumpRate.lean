module

public import NonLocalLib.Application.S15JumpRegular
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FunProp

/-!
# S15 · A finite-cutoff bound for the split approximation

Du, Tao, Tian and Yang, IMA J. Numer. Anal. 39 (2019), §4.4, Figure 2, p. 622.
https://doi.org/10.1093/imanum/dry011

The summable correction admits a uniform tail bound by telescoping
the reciprocal squares. This records the dependence on the horizon
instead of assuming that the two discretization scales coincide.
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.S15.FourierJump
open MeasureTheory Set Real Filter Topology

variable {N : ℕ} {δ C r t : ℝ}

def rateConstant (δ C : ℝ) : ℝ := (4/π) / C * (2/δ)

lemma rate_positive (hδ : 0 < δ) (hC : 0 < C) : 0 < rateConstant δ C := by
  unfold rateConstant
  positivity

lemma reciprocal_bound {m : ℕ} (hm : 0 < m) :
    1 / freq m ^ 2 ≤ 1 / (m:ℝ) - 1 / ((m:ℝ)+1) := by
  have hp : 0 < (m:ℝ) := by exact_mod_cast hm
  have hf := freq_pos m
  have he : 1 / (m:ℝ) - 1 / ((m:ℝ)+1) = 1 / ((m:ℝ) * (m+1)) := by
    field_simp
    ring
  rw [he]
  apply one_div_le_one_div_of_le (by positivity)
  unfold freq
  nlinarith [sq_nonneg (m:ℝ)]

lemma finite_error (hδ : 0 < δ) (hC : 0 < C) (hN : 0 < N)
    (ht : 2 ≤ freq N * δ) (t : ℝ) (m : ℕ) (hm : N ≤ m) :
    |regularSum δ C m t - regularSum δ C N t| ≤
      rateConstant δ C * (1 / N - 1 / m) := by
  induction m, hm using Nat.le_induction with
  | base => simp
  | succ m hm ih =>
    have h₁ : 2 ≤ freq m * δ := by
      refine ht.trans (mul_le_mul_of_nonneg_right ?_ hδ.le)
      unfold freq
      linarith [(show (N:ℝ) ≤ m by exact_mod_cast hm)]
    have h₂ : |regularMode δ C m t| ≤
        rateConstant δ C * (1 / m - 1 / ((m:ℝ)+1)) :=
      (regularMode_bound δ C m t).trans ((amplitude_estimate hδ hC h₁).trans
        (mul_le_mul_of_nonneg_left (reciprocal_bound (hN.trans_le hm))
          (rate_positive hδ hC).le))
    rw [show regularSum δ C (m+1) t =
      regularSum δ C m t + regularMode δ C m t from Finset.sum_range_succ _ _,
      add_sub_right_comm]
    refine (abs_add_le _ _).trans ((add_le_add ih h₂).trans_eq ?_)
    push_cast
    ring

/-- Explicit maximum error bound at every cutoff N with
(2N+1)δ at least two. -/
theorem split_error (hδ : 0 < δ) (hC : 0 < C) (hN : 0 < N)
    (ht : 2 ≤ freq N * δ) (t : ℝ) :
    |solution δ C t - splitApprox δ C N t| ≤ rateConstant δ C / N := by
  rw [solution,splitApprox,add_sub_add_left_eq_sub]
  refine le_of_tendsto (((regular_uniform hδ hC).tendsto_at t).sub_const
    (regularSum δ C N t)).abs ?_
  filter_upwards [eventually_ge_atTop N] with m hm
  refine (finite_error hδ hC hN ht t m hm).trans ?_
  rw [div_eq_mul_one_div (rateConstant δ C)]
  exact mul_le_mul_of_nonneg_left (sub_le_self _ (by positivity)) (rate_positive hδ hC).le

#print axioms split_error

end NonLocalLib.Application.S15.FourierJump
