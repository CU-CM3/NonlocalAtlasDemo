module

public import NonLocalLib.Application.H8CompleteBarrier
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# H8 · Geometry of the graded mesh

Stynes, O'Riordan and Gracia (2017), §3, (5.1), (5.7)–(5.14).
Write the cell factor τ² t^(α−2) in terms of its index. A second,
sharper bound applies to indices in the latter half of the mesh.
All constants here are independent of the time horizon.
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.H8Complete.Graded
open NonLocalLib.Application.H8 Real Set

variable {n k N : ℕ} {r α T : ℝ}

def spacing (z : ℕ → ℝ) (k : ℕ) := z (k+1) - z k

def order (α r : ℝ) := min (2-α) (r*α)

/-- Uniform upper factor for cell lengths relative to t_k/k. -/
def shape (r : ℝ) := r * 2^(r-1)

theorem grid_strict (hT : 0 < T) (hr : 1 ≤ r) (hN : 0 < N) :
    StrictMono (grid T r N) :=
  fun i j hij => grid_increasing hT (zero_lt_one.trans_le hr) hN i j hij

theorem positive (hT : 0 < T) (hr : 1 ≤ r) (hN : 0 < N) (hn : 0 < n) :
    0 < grid T r N n :=
  (grid_zero T (zero_lt_one.trans_le hr) N).symm.le.trans_lt (grid_strict hT hr hN hn)

theorem grid_end (hN : 0 < N) : grid T r N N = T := by
  rw [grid, div_self (show (N:ℝ) ≠ 0 by positivity), Real.one_rpow, mul_one]

/-- Self-similarity on the prefix ending at n. -/
theorem rescale (hn : 0 < n) (k : ℕ) :
    grid T r N k = grid (grid T r N n) r n k := by
  rw [grid, grid, grid, mul_assoc, ← Real.mul_rpow (by positivity) (by positivity)]
  congr 2
  rw [div_mul_div_comm]
  have hn' : (n:ℝ) ≠ 0 := by positivity
  rw [mul_comm (N:ℝ), mul_div_mul_left _ _ hn']

theorem ratio_le (hT : 0 < T) (hr : 1 ≤ r) (hN : 0 < N) (hn : 0 < n)
    (hk : k ≤ n) :
    grid T r N k ≤ grid T r N n * ((k:ℝ)/n) := by
  rcases Nat.eq_zero_or_pos k with rfl|hkp
  · rw [grid_zero T (zero_lt_one.trans_le hr), Nat.cast_zero, zero_div, mul_zero]
  rw [rescale (N := N) (T := T) (r := r) hn k]
  change _ * ((_ : ℝ) / _) ^ r ≤ _
  apply mul_le_mul_of_nonneg_left _ (positive hT hr hN hn).le
  have hl := (div_le_one (Nat.cast_pos.mpr hn : (0:ℝ) < n)).mpr (Nat.cast_le.mpr hk)
  simpa only [Real.rpow_one] using
    (Real.rpow_le_rpow_of_exponent_ge (show (0:ℝ) < k/n by positivity) hl hr)

/-- Every terminal cell is at least the average cell width
of the prefix finishing there. -/
theorem spacing_lower (hT : 0 < T) (hr : 1 ≤ r) (hN : 0 < N) (k : ℕ) :
    grid T r N (k+1) / ((k+1:ℕ):ℝ) ≤ spacing (grid T r N) k := by
  have e := ratio_le hT hr hN (Nat.succ_pos k) (Nat.le_succ k)
  unfold spacing
  rw [Nat.cast_succ] at e
  rw [Nat.cast_add, Nat.cast_one]
  have h : 0 < (k:ℝ)+1 := by positivity
  rw [← mul_div_assoc, le_div_iff₀ h] at e
  rw [div_le_iff₀ h]
  linarith only [e]

theorem ratio_upper (hr : 1 ≤ r) {y : ℝ} (hy : 1 < y) (hy' : y ≤ 2) :
    y^r - 1 ≤ shape r * (y-1) := by
  have hd (s : ℝ) (hs : s ∈ Ioo 1 y) : HasDerivAt (fun x : ℝ => x^r)
      (r * s^(r-1)) s := Real.hasDerivAt_rpow_const
        (Or.inl (zero_lt_one.trans hs.1).ne')
  have hc : ContinuousOn (fun x : ℝ => x^r) (Icc 1 y) :=
    (Real.continuous_rpow_const (zero_le_one.trans hr)).continuousOn
  obtain ⟨s,hs,e⟩ := exists_hasDerivAt_eq_slope _ _ hy hc hd
  rw [← div_le_iff₀ (sub_pos.mpr hy)]
  rw [Real.one_rpow] at e
  rw [← e]
  exact mul_le_mul_of_nonneg_left
    (rpow_le_rpow (zero_le_one.trans hs.1.le) (hs.2.le.trans hy') (sub_nonneg.mpr hr))
    (zero_le_one.trans hr)

theorem spacing_upper (hT : 0 < T) (hr : 1 ≤ r) (hN : 0 < N) (hk : 0 < k) :
    spacing (grid T r N) k ≤ shape r * grid T r N k / k := by
  have hp := positive hT hr hN hk
  have hk' : (0:ℝ) < k := Nat.cast_pos.mpr hk
  have hk₁ : (1:ℝ) ≤ k := by exact_mod_cast hk
  have e := ratio_upper hr (y := ((k:ℝ)+1)/k)
    (by rw [one_lt_div hk']; linarith) (by rw [div_le_iff₀ hk']; linarith)
  rw [show ((k:ℝ)+1)/k-1 = 1/k by field_simp; ring] at e
  unfold spacing
  rw [rescale (N := N) (T := T) (r := r) hk (k+1)]
  change grid T r N k * (((k+1:ℕ):ℝ) / k)^r - grid T r N k ≤ _
  rw [Nat.cast_add, Nat.cast_one]
  exact le_trans (le_of_eq (by ring)) ((mul_le_mul_of_nonneg_left e hp.le).trans_eq (by ring))

theorem old_scale (ha : 0 < α) (hT : 0 < T) (hr : 1 ≤ r) (hN : 0 < N)
    (hk : 0 < k) (hkn : k ≤ n) :
    (grid T r N k)^α / (k:ℝ)^2 ≤ (grid T r N n)^α * (n:ℝ)^(-order α r) := by
  have hk₁ : (1:ℝ) ≤ k := by exact_mod_cast hk
  have hn := hk.trans_le hkn
  rw [rescale (T := T) (r := r) (N := N) hn k, div_eq_mul_inv,
    ← Real.rpow_two, ← Real.rpow_neg (Nat.cast_nonneg k)]
  have ho : order α r ≤ 2 := (min_le_left _ _).trans (sub_le_self _ ha.le)
  exact (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hk₁
    (neg_le_neg ho)) (rpow_nonneg
    (positive (positive hT hr hN hn) hr hn hk).le _)).trans
      (grade (positive hT hr hN hn) hk hkn (min_le_right _ _))

/-- For second-half cells k+1 > n/2 with k ≥ 1,
n ≤ 4k and the exponent 2 is retained before weighting. -/
theorem new_scale (ha : 0 < α) (hT : 0 < T) (hr : 1 ≤ r) (hN : 0 < N)
    (hk : 0 < k) (hkn : k ≤ n) (hnear : n < 2*(k+1)) :
    (grid T r N k)^α / (k:ℝ)^2 ≤ 16 * ((grid T r N n)^α / (n:ℝ)^2) := by
  have hn := hk.trans_le hkn
  have e : (n:ℝ) ≤ 4*k := by exact_mod_cast (show n ≤ 4*k by omega)
  have hpow := rpow_le_rpow (positive hT hr hN hk).le
    ((grid_strict hT hr hN).monotone hkn) ha.le
  have he : (n:ℝ)^2 ≤ 16*(k:ℝ)^2 := by
    linarith only [pow_le_pow_left₀ (Nat.cast_nonneg n : (0:ℝ) ≤ n) e 2]
  rw [← mul_div_assoc, div_le_div_iff₀ (by positivity) (by positivity)]
  exact (mul_le_mul hpow he (sq_nonneg _) (rpow_nonneg (positive hT hr hN hn).le _)).trans_eq
    (by ring)

#print axioms spacing_lower
#print axioms spacing_upper
#print axioms old_scale
#print axioms new_scale

end NonLocalLib.Application.H8Complete.Graded
