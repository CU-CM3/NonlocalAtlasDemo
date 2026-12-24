module

public import NonLocalLib.Kernel.ExtensionMode
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Weighted extension equation for one eigenvalue

The positive conormal flux is minus the weighted vertical derivative.
The complementary order appears in the exact formula at every height.
Applying the same formula twice recovers the differential equation.
-/

@[expose] public section

noncomputable section

open MeasureTheory Set Filter Topology

namespace NonLocalLib.Kernel.Extension

variable {s m y : ℝ}

def constant (s : ℝ) : ℝ :=
  (2 : ℝ) ^ (1 - 2 * s) * Real.Gamma (1 - s) / Real.Gamma s

def mode (s m y : ℝ) := profile s (m * y ^ 2 / 4)
def flux (s m y : ℝ) := -(y ^ (1 - 2 * s) * deriv (mode s m) y)

theorem complement (hs : s ∈ Ioo (0 : ℝ) 1) : 1 - s ∈ Ioo (0 : ℝ) 1 :=
  ⟨sub_pos.mpr hs.2, sub_lt_self _ hs.1⟩

theorem constant_pos (hs : s ∈ Ioo (0 : ℝ) 1) : 0 < constant s :=
  div_pos (mul_pos (Real.rpow_pos_of_pos two_pos _) (Real.Gamma_pos_of_pos (complement hs).1))
    (Real.Gamma_pos_of_pos hs.1)

theorem constant_pair (hs : s ∈ Ioo (0 : ℝ) 1) : constant s * constant (1 - s) = 1 := by
  have p := Real.Gamma_pos_of_pos hs.1
  have q := Real.Gamma_pos_of_pos (complement hs).1
  have pair : (2 : ℝ) ^ (1 - 2 * s) * (2 : ℝ) ^ (1 - 2 * (1 - s)) = 1 := by
    rw [← Real.rpow_add two_pos, show 1 - 2 * s + (1 - 2 * (1 - s)) = 0 by ring,
      Real.rpow_zero]
  unfold constant
  rw [sub_sub_cancel]
  field_simp
  exact pair

theorem mode_zero (hs : 0 < s) (hm : 0 < m) : Tendsto (mode s m) (𝓝[>] 0) (𝓝 1) := by
  have z : Tendsto (fun y : ℝ => y) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  apply (profile_zero hs).comp (f := fun y => m * y ^ 2 / 4)
  apply tendsto_nhdsWithin_iff.mpr
  refine ⟨?_, ?_⟩
  · simpa using ((z.pow 2).const_mul m).div_const 4
  · filter_upwards [self_mem_nhdsWithin] with y hy
    change 0 < y at hy
    change 0 < m * y ^ 2 / 4
    positivity

theorem mode_at_top (hs : 0 < s) (hm : 0 < m) : Tendsto (mode s m) atTop (𝓝 0) := by
  have t : Tendsto (fun y : ℝ => m * y ^ 2 / 4) atTop atTop :=
    ((tendsto_pow_atTop (by decide : (2 : ℕ) ≠ 0)).const_mul_atTop hm).atTop_div_const
      (by norm_num)
  exact (profile_top hs).comp t

theorem mode_range (hs : 0 < s) (hm : 0 < m) (y : ℝ) : mode s m y ∈ Icc (0 : ℝ) 1 :=
  ⟨profile_nonneg hs _, profile_le hs (by positivity)⟩

theorem mode_deriv (hs : s ∈ Ioo (0 : ℝ) 1) (hm : 0 < m) (hy : 0 < y) :
    HasDerivAt (mode s m)
      (-((m * y ^ 2 / 4) ^ (s - 1)) * (Real.Gamma (1 - s) / Real.Gamma s) *
        mode (1 - s) m y * (m * y / 2)) y := by
  have inner : HasDerivAt (fun t : ℝ => m * t ^ 2 / 4) (m * y / 2) y := by
    convert (((hasDerivAt_id' y).pow 2).const_mul m).div_const 4 using 1
    norm_num
    ring
  exact (profile_deriv hs.1 hs.2 (show 0 < m * y ^ 2 / 4 by positivity)).comp y inner

private theorem scale (s : ℝ) (hm : 0 < m) (hy : 0 < y) :
    y ^ (1 - 2 * s) * (m * y ^ 2 / 4) ^ (s - 1) * (m * y / 2) =
      (2 : ℝ) ^ (1 - 2 * s) * m ^ s := by
  have square (z : ℝ) (hz : 0 < z) : (z ^ 2) ^ (s - 1) = z ^ (2 * (s - 1)) := by
    simpa using (Real.rpow_natCast_mul hz.le 2 (s - 1)).symm
  have a : y ^ (1 - 2 * s) * (y ^ 2) ^ (s - 1) * y = 1 := by
    rw [square y hy, ← Real.rpow_add hy, show 1 - 2 * s + 2 * (s - 1) = -1 by ring,
      Real.rpow_neg_one, inv_mul_cancel₀ hy.ne']
  have b : (2 : ℝ) ^ (1 - 2 * s) * 4 ^ (s - 1) * 2 = 1 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, square 2 two_pos, ← Real.rpow_add two_pos,
      show 1 - 2 * s + 2 * (s - 1) = -1 by ring, Real.rpow_neg_one]
    norm_num
  have c : m ^ (s - 1) * m = m ^ s := by
    rw [← Real.rpow_add_one hm.ne', sub_add_cancel]
  rw [Real.div_rpow (by positivity) (by norm_num), Real.mul_rpow hm.le (sq_nonneg _)]
  apply (mul_left_inj' (show (4 : ℝ) ^ (s - 1) * 2 ≠ 0 by positivity)).mp
  calc
    _ = (y ^ (1 - 2 * s) * (y ^ 2) ^ (s - 1) * y) * (m ^ (s - 1) * m) := by
      field_simp
    _ = ((2 : ℝ) ^ (1 - 2 * s) * 4 ^ (s - 1) * 2) * m ^ s := by rw [a, b, c]
    _ = _ := by ring

theorem flux_formula (hs : s ∈ Ioo (0 : ℝ) 1) (hm : 0 < m) (hy : 0 < y) :
    flux s m y = constant s * m ^ s * mode (1 - s) m y := by
  rw [flux, (mode_deriv hs hm hy).deriv]
  calc
    _ = (y ^ (1 - 2 * s) * (m * y ^ 2 / 4) ^ (s - 1) * (m * y / 2)) *
        (Real.Gamma (1 - s) / Real.Gamma s) * mode (1 - s) m y := by ring
    _ = _ := by rw [scale s hm hy, constant]; ring

theorem flux_limit (hs : s ∈ Ioo (0 : ℝ) 1) (hm : 0 < m) :
    Tendsto (flux s m) (𝓝[>] 0) (𝓝 (constant s * m ^ s)) := by
  have h := (mode_zero (complement hs).1 hm).const_mul (constant s * m ^ s)
  rw [mul_one] at h
  apply h.congr'
  filter_upwards [self_mem_nhdsWithin] with y hy
  exact (flux_formula hs hm hy).symm

def boundary (s m y : ℝ) := constant s * m ^ s * mode (1 - s) m y

theorem derivative_complement (hs : s ∈ Ioo (0 : ℝ) 1) (hm : 0 < m) (hy : 0 < y) :
    deriv (mode (1 - s) m) y =
      -(y ^ (1 - 2 * s) * (constant (1 - s) * m ^ (1 - s) * mode s m y)) := by
  have v := flux_formula (complement hs) hm hy
  rw [sub_sub_cancel] at v
  have eq : y ^ (1 - 2 * s) * y ^ (1 - 2 * (1 - s)) = 1 := by
    rw [← Real.rpow_add hy, show 1 - 2 * s + (1 - 2 * (1 - s)) = 0 by ring, Real.rpow_zero]
  rw [← v, flux, mul_neg, neg_neg, ← mul_assoc, eq, one_mul]

theorem boundary_deriv (hs : s ∈ Ioo (0 : ℝ) 1) (hm : 0 < m) (hy : 0 < y) :
    HasDerivAt (boundary s m) (-(m * y ^ (1 - 2 * s) * mode s m y)) y := by
  have b := (mode_deriv (complement hs) hm hy).differentiableAt.hasDerivAt
  rw [derivative_complement hs hm hy] at b
  have eq : m ^ s * m ^ (1 - s) = m := by
    rw [← Real.rpow_add hm, add_sub_cancel, Real.rpow_one]
  have id : constant s * m ^ s *
      -(y ^ (1 - 2 * s) * (constant (1 - s) * m ^ (1 - s) * mode s m y)) =
      -(m * y ^ (1 - 2 * s) * mode s m y) := by
    calc
      _ = -((constant s * constant (1 - s)) * (m ^ s * m ^ (1 - s)) *
        y ^ (1 - 2 * s) * mode s m y) := by ring
      _ = _ := by rw [constant_pair hs, eq, one_mul]
  rw [← id]
  exact b.const_mul _

/-- The weighted harmonic equation in divergence form. -/
theorem harmonic (hs : s ∈ Ioo (0 : ℝ) 1) (hm : 0 < m) (hy : 0 < y) :
    HasDerivAt (fun t : ℝ => t ^ (1 - 2 * s) * deriv (mode s m) t)
      (m * y ^ (1 - 2 * s) * mode s m y) y := by
  have h := (boundary_deriv hs hm hy).neg
  rw [neg_neg] at h
  apply h.congr_of_eventuallyEq
  filter_upwards [Ioi_mem_nhds hy] with t ht
  change _ = -boundary s m t
  rw [boundary, ← flux_formula hs hm ht, flux, neg_neg]

theorem mode_value (hs : 0 < s) (m : ℝ) : mode s m 0 = 1 := by
  have g : (∫ t in Ioi (0 : ℝ), weight s t) = Real.Gamma s :=
    (Real.Gamma_eq_integral hs).symm
  simp only [mode, profile, zero_pow (by decide : 2 ≠ 0), mul_zero, zero_div, kernel,
    neg_zero, Real.exp_zero, mul_one, g, div_self (Real.Gamma_pos_of_pos hs).ne']

def density (s m y : ℝ) :=
  y ^ (1 - 2 * s) * (m * mode s m y ^ 2 + deriv (mode s m) y ^ 2)

/-- A global identity obtained from the exact mode equation. Both
singular endpoints are treated by the improper fundamental theorem. -/
theorem energy (hs : s ∈ Ioo (0 : ℝ) 1) (hm : 0 < m) :
    IntegrableOn (density s m) (Ioi 0) ∧
      (∫ y in Ioi (0 : ℝ), density s m y) = constant s * m ^ s := by
  let G (y : ℝ) := -(mode s m y * boundary s m y)
  have atZero : G 0 = -(constant s * m ^ s) := by
    unfold G
    rw [boundary, mode_value hs.1, mode_value (complement hs).1, one_mul, mul_one]
  have cont : ContinuousWithinAt G (Ici 0) 0 := by
    rw [← continuousWithinAt_Ioi_iff_Ici, ContinuousWithinAt, atZero]
    have z := (mode_zero hs.1 hm).mul ((mode_zero (complement hs).1 hm).const_mul
      (constant s * m ^ s))
    rw [mul_one, one_mul] at z
    exact z.neg
  have top : Tendsto G atTop (𝓝 0) := by
    have t := ((mode_at_top hs.1 hm).mul ((mode_at_top (complement hs).1 hm).const_mul
      (constant s * m ^ s))).neg
    rw [mul_zero, zero_mul, neg_zero] at t
    exact t
  have d (y : ℝ) (hy : y ∈ Ioi (0 : ℝ)) : HasDerivAt G (density s m y) y := by
    have dm := (mode_deriv hs hm hy).differentiableAt.hasDerivAt
    have b := (dm.mul (boundary_deriv hs hm hy)).neg
    rw [boundary, ← flux_formula hs hm hy, flux] at b
    convert b using 1
    unfold density
    ring
  have pos (y : ℝ) (hy : y ∈ Ioi (0 : ℝ)) : 0 ≤ density s m y :=
    mul_nonneg (Real.rpow_nonneg (mem_Ioi.mp hy).le _)
      (add_nonneg (mul_nonneg hm.le (sq_nonneg _)) (sq_nonneg _))
  exact ⟨integrableOn_Ioi_deriv_of_nonneg cont d pos top, by
    rw [integral_Ioi_of_hasDerivAt_of_nonneg cont d pos top, atZero, zero_sub, neg_neg]⟩

end NonLocalLib.Kernel.Extension
