module

public import NonLocalLib.Application.H8CompleteGradedMesh
public import NonLocalLib.Kernel.CaputoInterpolation
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# H8 · Graded error bounds before summation

For the estimate of Lemma 5.2, use a truncated kernel on older
cells and the full kernel near the terminal time. Both sequences of
increments telescope. This avoids a case split at r(1+α)=2.
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.H8Complete.Graded
open NonLocalLib.Application.H8 Real Set NonLocalLib.Kernel.CaputoCell
open NonLocalLib.Kernel.CaputoInterpolation

variable {n k N : ℕ} {r α T M : ℝ}

def coefficient (M r : ℝ) := M * (shape r)^2

def coarse (M r α t : ℝ) (n : ℕ) := coefficient M r * (t^α * (n:ℝ)^(-order α r))

def fine (M r α t : ℝ) (n : ℕ) := 16 * coefficient M r * (t^α / (n:ℝ)^2)

def cap (α t : ℝ) := 2^α * t^(-α)

theorem coarse_nonneg (hm : 0 ≤ M) {t : ℝ} (ht : 0 < t) : 0 ≤ coarse M r α t n := by
  unfold coarse coefficient
  positivity

theorem fine_nonneg (hm : 0 ≤ M) {t : ℝ} (ht : 0 < t) : 0 ≤ fine M r α t n := by
  unfold fine coefficient
  positivity

theorem cap_nonneg {t : ℝ} (ht : 0 < t) : 0 ≤ cap α t := by
  unfold cap
  positivity

theorem scaled (hT : 0 < T) (hr : 1 ≤ r) (hN : 0 < N) (hm : 0 ≤ M) (hk : 0 < k) :
    cost α M (grid T r N k) (grid T r N (k+1)) ≤
    coefficient M r * ((grid T r N k)^α / (k:ℝ)^2) := by
  have hp := positive hT hr hN hk
  have hs := spacing_upper hT hr hN hk
  have hd := sub_nonneg.mpr ((grid_strict hT hr hN) (Nat.lt_succ_self k)).le
  have he : (grid T r N k)^(α-2) * (grid T r N k)^2 = (grid T r N k)^α := by
    rw [← Real.rpow_two, ← Real.rpow_add hp, sub_add_cancel]
  refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hd hs 2)
    (show 0 ≤ M*(grid T r N k)^(α-2) by positivity)).trans_eq ?_
  unfold coefficient
  rw [← he]
  ring

theorem coarse_cost (ha : 0 < α) (hT : 0 < T) (hr : 1 ≤ r) (hN : 0 < N)
    (hm : 0 ≤ M) (hk : 0 < k) (hkn : k ≤ n) :
    cost α M (grid T r N k) (grid T r N (k+1)) ≤ coarse M r α (grid T r N n) n := by
  exact (scaled hT hr hN hm hk).trans
    (mul_le_mul_of_nonneg_left (old_scale ha hT hr hN hk hkn) (by unfold coefficient; positivity))

theorem fine_cost (ha : 0 < α) (hT : 0 < T) (hr : 1 ≤ r) (hN : 0 < N)
    (hm : 0 ≤ M) (hk : 0 < k) (hkn : k ≤ n) (hnear : n < 2*(k+1)) :
    cost α M (grid T r N k) (grid T r N (k+1)) ≤ fine M r α (grid T r N n) n := by
  refine (scaled hT hr hN hm hk).trans
    ((mul_le_mul_of_nonneg_left (new_scale ha hT hr hN hk hkn hnear)
      (show 0 ≤ coefficient M r by unfold coefficient; positivity)).trans_eq ?_)
  unfold fine
  ring

theorem cap_eq (ha : 0 < α) (hT : 0 < T) (hr : 1 ≤ r) (hN : 0 < N)
    (hn : 0 < n) (hearly : 2*k ≤ n) :
    min (kernel α (grid T r N n) (grid T r N k)) (cap α (grid T r N n)) =
      kernel α (grid T r N n) (grid T r N k) := by
  have hp := positive hT hr hN hn
  have e := ratio_le hT hr hN hn (show k ≤ n by omega)
  have h : (k:ℝ) / n ≤ 1/2 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    have h' : (2:ℝ)*k ≤ n := by exact_mod_cast hearly
    linarith only [h']
  have hl : grid T r N n / 2 ≤ grid T r N n - grid T r N k := by
    linarith only [e, mul_le_mul_of_nonneg_left h hp.le]
  refine min_eq_left ((Real.rpow_le_rpow_of_nonpos (by positivity) hl
    (neg_nonpos.mpr ha.le)).trans_eq ?_)
  unfold cap
  rw [div_rpow hp.le (by norm_num), Real.rpow_neg (show (0:ℝ) ≤ 2 by norm_num),
    div_inv_eq_mul, mul_comm]

theorem first_scale (ha : 0 < α) (hT : 0 < T) (hr : 1 ≤ r) (hN : 0 < N)
    (hn : 0 < n) :
    (grid T r N 1)^α * (grid T r N n)^(-α) ≤ (n:ℝ)^(-order α r) := by
  have hp := positive hT hr hN hn
  have h := old_scale ha hT hr hN (Nat.lt_succ_self 0) hn
  rw [Nat.cast_one, one_pow, div_one] at h
  rw [Real.rpow_neg hp.le, ← div_eq_mul_inv, div_le_iff₀ (rpow_pos_of_pos hp _), mul_comm]
  exact h

theorem coarse_rate {t : ℝ} (ht : 0 < t) :
    coarse M r α t n * cap α t = coefficient M r * 2^α * (n:ℝ)^(-order α r) := by
  have ht' := rpow_pos_of_pos ht α
  unfold coarse cap
  rw [Real.rpow_neg ht.le]
  field_simp

theorem fine_rate (ha : 0 < α) (hT : 0 < T) (hr : 1 ≤ r) (hN : 0 < N)
    (hm : 0 ≤ M) (k : ℕ) :
    fine M r α (grid T r N (k+1)) (k+1) *
      (spacing (grid T r N) k)^(-α) ≤
      16 * coefficient M r * ((k+1:ℕ):ℝ)^(-order α r) := by
  have hp := positive hT hr hN (Nat.succ_pos k)
  have h := Real.rpow_le_rpow_of_nonpos
    (show 0 < grid T r N (k+1) / ((k+1:ℕ):ℝ) by positivity)
    (spacing_lower hT hr hN k) (neg_nonpos.mpr ha.le)
  have hk : (1:ℝ) ≤ ((k+1:ℕ):ℝ) := by exact_mod_cast Nat.succ_pos k
  have e := Real.rpow_le_rpow_of_exponent_le hk (show α-2 ≤ -order α r by
    linarith only [show order α r ≤ 2-α from min_le_left _ _])
  refine (mul_le_mul_of_nonneg_left h (fine_nonneg hm hp)).trans
    ((le_of_eq ?_).trans (mul_le_mul_of_nonneg_left e
      (show 0 ≤ 16 * coefficient M r by unfold coefficient; positivity)))
  have hn : (0:ℝ) < ((k+1:ℕ):ℝ) := by positivity
  have h1 := Real.rpow_pos_of_pos hp α
  have h2 := Real.rpow_pos_of_pos hn α
  unfold fine
  rw [div_rpow hp.le hn.le, Real.rpow_neg hp.le, Real.rpow_neg hn.le,
    Real.rpow_sub hn, Real.rpow_two]
  field_simp

#print axioms cap_eq
#print axioms fine_rate

end NonLocalLib.Application.H8Complete.Graded
