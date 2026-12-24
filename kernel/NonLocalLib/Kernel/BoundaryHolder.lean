module

public import NonLocalLib.Kernel.HolderExtension
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Boundary oscillation and interior estimates

Combine an interior estimate with loss R^(−M) and a boundary oscillation
estimate of order η. The cut occurs at R = 2r^q with q between zero and one.
-/

@[expose] public section
noncomputable section
open Metric Set

namespace NonLocalLib.Kernel.BoundaryHolder

variable {X : Type*} [MetricSpace X] {Ω : Set X} {v : X → ℝ}
    {C M β η q α : ℝ}

/-- Distance to the boundary in the ambient metric. -/
def radius (Ω : Set X) (x : X) : ℝ := infDist x (frontier Ω)

/-- Supremum, interior and boundary estimates for an interior function.
The last field only tests points inside Ω. -/
structure Estimates (Ω : Set X) (v : X → ℝ) (C M β η : ℝ) : Prop where
  bound : ∀ x ∈ Ω, |v x| ≤ C
  inside : ∀ x ∈ Ω, ∀ y ∈ Ω, dist x y < radius Ω x / 2 →
    |v x - v y| ≤ C * (1 + radius Ω x ^ (-M)) * dist x y ^ β
  boundary : ∀ z ∈ frontier Ω, ∀ ρ : ℝ, 0 < ρ →
    ∀ x ∈ Ω, ∀ y ∈ Ω, dist x z < ρ → dist y z < ρ → |v x - v y| ≤ C * ρ ^ η

/-- Absorb the loss in the interior estimate using the small-distance regime. -/
theorem interior_power {r R : ℝ} (hM : 0 ≤ M) (hq : q ∈ Ioc 0 1)
    (hα : α ≤ β - q * M) (hr : r ∈ Ioc 0 1) (hR : r ^ q ≤ R) :
    (1 + R ^ (-M)) * r ^ β ≤ 2 * r ^ α := by
  have hrq := Real.rpow_pos_of_pos hr.1 q
  have h1 := Real.rpow_le_one hr.1.le hr.2 hq.1.le
  have hm := Real.rpow_le_rpow_of_nonpos hrq hR (neg_nonpos.mpr hM)
  have hge := Real.one_le_rpow_of_pos_of_le_one_of_nonpos hrq h1 (neg_nonpos.mpr hM)
  calc
    _ ≤ (2 * (r ^ q) ^ (-M)) * r ^ β :=
      mul_le_mul_of_nonneg_right (by linarith) (Real.rpow_nonneg hr.1.le _)
    _ = 2 * r ^ (β - q * M) := by
      rw [mul_assoc, ← Real.rpow_mul hr.1.le, ← Real.rpow_add hr.1]
      ring_nf
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_ge hr.1 hr.2 hα) (by norm_num)

/-- A single nearest boundary point and a ball covering both interior points
suffice in the complementary regime. -/
theorem Estimates.holder [ProperSpace X] (h : Estimates Ω v C M β η)
    (hne : (frontier Ω).Nonempty) (hC : 0 ≤ C) (hM : 0 ≤ M) (hq : q ∈ Ioc 0 1)
    (ha : 0 < α) (ha₁ : α ≤ β - q*M) (ha₂ : α ≤ q*η)
    (x : X) (hx : x ∈ Ω) (y : X) (hy : y ∈ Ω) :
    |v x - v y| ≤ C * (2 + (4:ℝ) ^ η) * dist x y ^ α := by
  let r := dist x y
  have hfour : 0 < (4:ℝ) ^ η := by positivity
  have hlarge : 2*C ≤ C * (2 + (4:ℝ) ^ η) := by nlinarith
  by_cases he : x = y
  · subst y
    rw [sub_self, abs_zero]
    positivity
  have hr : 0 < r := dist_pos.mpr he
  rcases le_total 1 r with h1 | h1
  · have hsum := (abs_sub (v x) (v y)).trans (add_le_add (h.bound x hx) (h.bound y hy))
    exact hsum.trans ((by linarith : C + C ≤ C * (2 + (4:ℝ) ^ η)).trans
      (le_mul_of_one_le_right (by positivity) (Real.one_le_rpow h1 ha.le)))
  have hrq := Real.rpow_pos_of_pos hr q
  have hsmall : r ≤ r ^ q := by
    simpa using Real.rpow_le_rpow_of_exponent_ge hr h1 hq.2
  rcases lt_or_ge (2 * r ^ q) (radius Ω x) with hR | hR
  · have hy' : r < radius Ω x / 2 := by linarith
    refine (h.inside x hx y hy hy').trans ?_
    rw [mul_assoc]
    refine (mul_le_mul_of_nonneg_left (interior_power hM hq ha₁ ⟨hr, h1⟩
      (by linarith : r ^ q ≤ radius Ω x)) hC).trans ?_
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (by linarith) (Real.rpow_nonneg hr.le _)
  · obtain ⟨z, hz, hz'⟩ := isClosed_frontier.exists_infDist_eq_dist hne x
    have hzx : dist x z ≤ 2 * r ^ q := hz'.symm.trans_le hR
    have hzy : dist y z < 4 * r ^ q := by
      have ht := dist_triangle y x z
      rw [dist_comm y x] at ht
      change dist y z ≤ r + dist x z at ht
      linarith
    refine (h.boundary z hz (4*r^q) (by positivity) x hx y hy (by linarith) hzy).trans ?_
    rw [Real.mul_rpow (by norm_num : (0:ℝ) ≤ 4) hrq.le, ← Real.rpow_mul hr.le, ← mul_assoc]
    exact mul_le_mul (by nlinarith) (Real.rpow_le_rpow_of_exponent_ge hr h1 ha₂)
      (Real.rpow_nonneg hr.le _) (by positivity)

/-- Choose a positive output exponent below any given threshold in (0,1].
The constants and exponent are independent of the function values. -/
theorem Estimates.extension [ProperSpace X] (h : Estimates Ω v C M β η)
    (hΩ : Ω.Nonempty) (hne : (frontier Ω).Nonempty)
    (hC : 0 ≤ C) (hM : 0 < M) (hβ : 0 < β) (hη : 0 < η)
    {t : ℝ} (ht : t ∈ Ioc 0 1) :
    ∃ α ∈ Ioo 0 t, ∃ F : X → ℝ, EqOn F v Ω ∧ Continuous F ∧
      (∀ x ∈ closure Ω, |F x| ≤ C) ∧
      ∀ x y, |F x - F y| ≤ C * (2 + (4:ℝ) ^ η) * dist x y ^ α := by
  let q := min 1 ((β/2) / M)
  have hq : q ∈ Ioc 0 1 := ⟨lt_min zero_lt_one (by positivity), min_le_left _ _⟩
  have hqm : q * M ≤ β / 2 := (le_div_iff₀ hM).mp (min_le_right _ _)
  let α := min (t/2) (min (β - q*M) (q*η))
  have ha : 0 < α := lt_min (half_pos ht.1) (lt_min (by linarith) (mul_pos hq.1 hη))
  have hat : α < t := (min_le_left _ _).trans_lt (half_lt_self ht.1)
  have hlow : α ≤ min (β - q*M) (q*η) := min_le_right _ _
  have hh := h.holder hne hC hM.le hq ha (hlow.trans (min_le_left _ _))
    (hlow.trans (min_le_right _ _))
  refine ⟨α, ⟨ha, hat⟩, HolderExtension.envelope Ω v (C * (2 + (4:ℝ) ^ η)) α, ?_⟩
  exact HolderExtension.extend hΩ ⟨ha, hat.le.trans ht.2⟩ (by positivity) h.bound hh

end NonLocalLib.Kernel.BoundaryHolder
