module

public import NonLocalLib.Kernel.BoundaryHolder
import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Hölder estimates for a quotient by a power of boundary distance

The numerator has zero boundary values and a Hölder estimate on the closure.
This yields a uniform bound for the quotient and an interior estimate losing
one power of the denominator. Boundary oscillation is an independent input.
-/

@[expose] public section
noncomputable section

open Metric Set

namespace NonLocalLib.Kernel.BoundaryHolder

variable {X : Type*} [MetricSpace X] {Ω : Set X} {u : X → ℝ}
    {s C D η : ℝ}

def quotient (Ω : Set X) (s : ℝ) (u : X → ℝ) (x : X) : ℝ :=
  u x / radius Ω x ^ s

theorem radius_pos (ho : IsOpen Ω) (hne : (frontier Ω).Nonempty)
    {x : X} (hx : x ∈ Ω) : 0 < radius Ω x := by
  apply (isClosed_frontier.notMem_iff_infDist_pos hne).mp
  rw [ho.frontier_eq]
  exact fun h => h.2 hx

theorem radius_power (Ω : Set X) (hs : s ∈ Ioc 0 1) (x y : X) :
    |radius Ω x ^ s - radius Ω y ^ s| ≤ dist x y ^ s := by
  have h (a b : X) : radius Ω a ^ s - radius Ω b ^ s ≤ dist a b ^ s := by
    apply sub_le_iff_le_add'.mpr
    exact (Real.rpow_le_rpow infDist_nonneg infDist_le_infDist_add_dist hs.1.le).trans
      (Real.rpow_add_le_add_rpow infDist_nonneg dist_nonneg hs.1.le hs.2)
  exact abs_sub_le_iff.mpr ⟨h x y, by rw [dist_comm]; exact h y x⟩

variable [ProperSpace X]

theorem quotient_bound (ho : IsOpen Ω) (hne : (frontier Ω).Nonempty)
    (hz : ∀ z ∈ frontier Ω, u z = 0)
    (hu : ∀ x ∈ closure Ω, ∀ y ∈ closure Ω, |u x - u y| ≤ C * dist x y ^ s)
    {x : X} (hx : x ∈ Ω) : |quotient Ω s u x| ≤ C := by
  have hp := Real.rpow_pos_of_pos (radius_pos ho hne hx) s
  obtain ⟨z, hz', he⟩ := isClosed_frontier.exists_infDist_eq_dist hne x
  have h := hu x (subset_closure hx) z (frontier_subset_closure hz')
  rw [hz z hz', sub_zero, ← he] at h
  rw [quotient, abs_div, abs_of_pos hp, div_le_iff₀ hp]
  exact h

/-- Derive both the boundedness and the interior estimates for the quotient.
Here the interior exponent and the loss exponent can both be taken to be s. -/
theorem quotient_estimates (ho : IsOpen Ω) (hne : (frontier Ω).Nonempty)
    (hs : s ∈ Ioc 0 1) (hC : 0 ≤ C) (hD : 0 ≤ D)
    (hz : ∀ z ∈ frontier Ω, u z = 0)
    (hu : ∀ x ∈ closure Ω, ∀ y ∈ closure Ω, |u x - u y| ≤ C * dist x y ^ s)
    (hb : ∀ z ∈ frontier Ω, ∀ ρ : ℝ, 0 < ρ →
      ∀ x ∈ Ω, ∀ y ∈ Ω, dist x z < ρ → dist y z < ρ →
        |quotient Ω s u x - quotient Ω s u y| ≤ D * ρ ^ η) :
    Estimates Ω (quotient Ω s u) (2*C + D) s s η := by
  have hsup (x : X) (hx : x ∈ Ω) := quotient_bound ho hne hz hu hx
  refine ⟨fun x hx => (hsup x hx).trans (by linarith), ?_, ?_⟩
  · intro x hx y hy _
    let v := quotient Ω s u
    let r := dist x y
    have hpx := Real.rpow_pos_of_pos (radius_pos ho hne hx) s
    have hpy := Real.rpow_pos_of_pos (radius_pos ho hne hy) s
    have he : (v x - v y) * radius Ω x ^ s =
        u x - u y + v y * (radius Ω y ^ s - radius Ω x ^ s) := by
      unfold v quotient
      field_simp
      ring
    have hq : |v x - v y| * radius Ω x ^ s ≤ 2*C * r ^ s := by
      rw [← abs_of_pos hpx, ← abs_mul, he]
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul, abs_sub_comm (radius Ω y ^ s)]
      have h₁ := hu x (subset_closure hx) y (subset_closure hy)
      have h₂ := mul_le_mul (hsup y hy) (radius_power Ω hs x y) (abs_nonneg _) hC
      exact (add_le_add h₁ h₂).trans_eq (by unfold r; ring)
    have hinv := Real.rpow_pos_of_pos (radius_pos ho hne hx) (-s)
    apply le_trans ((le_div_iff₀ hpx).mpr hq)
    rw [show 2*C * r ^ s / radius Ω x ^ s = 2*C * radius Ω x ^ (-s) * r ^ s by
      rw [Real.rpow_neg (radius_pos ho hne hx).le]; ring]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul (le_add_of_nonneg_right hD) (le_add_of_nonneg_left zero_le_one)
        hinv.le (by positivity)) (Real.rpow_nonneg dist_nonneg _)
  · intro z hz' ρ hρ x hx y hy hx' hy'
    exact (hb z hz' ρ hρ x hx y hy hx' hy').trans
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (by positivity))
        (Real.rpow_nonneg hρ.le _))

end NonLocalLib.Kernel.BoundaryHolder
