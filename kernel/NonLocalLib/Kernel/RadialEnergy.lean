module

public import NonLocalLib.Kernel.Frequency
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-!
# Compression competitors and normalized radial energy

For positive homogeneity exponent, a single comparison radius suffices.
Compute the shell integral exactly before differentiating the normalized energy.
-/

@[expose] public section
noncomputable section

open Set Filter Topology

namespace NonLocalLib.Kernel.RadialEnergy

variable {k t r R : ℝ} {D dD N : ℝ → ℝ}

/-- Radial integral of the tangential energy of a degree-zero extension. -/
def shell (k t : ℝ) : ℝ := ∫ s in t..1, s ^ (k - 1)

/-- The outer radius is scaled to one. -/
theorem shell_eq (hk : 0 < k) : shell k t = (1 - t ^ k) / k := by
  unfold shell
  rw [integral_rpow (Or.inl (by linarith : -1 < k - 1)), sub_add_cancel, Real.one_rpow]

/-- Remove the compression parameter from a single comparison inequality.
Here `energy` is the bulk energy and `tangent` the tangential surface integral. -/
theorem comparison {energy tangent : ℝ} (hk : 0 < k) (ht : t ∈ Ioo 0 1)
    (h : energy ≤ t ^ k * energy + shell k t * r * tangent) :
    k * energy ≤ r * tangent := by
  rw [shell_eq hk] at h
  have hp := sub_pos.mpr (Real.rpow_lt_one ht.1.le ht.2 hk)
  apply (mul_le_mul_iff_right₀ hp).mp
  have h' := mul_le_mul_of_nonneg_left h hk.le
  rw [show k * (t ^ k * energy + (1 - t ^ k) / k * r * tangent) =
      k * (t ^ k * energy) + (1 - t ^ k) * (r * tangent) by field_simp] at h'
  linarith

/-- Scale-invariant normalization for an energy of degree `k`. -/
def normalized (k : ℝ) (D : ℝ → ℝ) (r : ℝ) : ℝ := r ^ (-k) * D r

theorem derivative (hr : 0 < r) (h : HasDerivAt D (dD r) r) :
    HasDerivAt (normalized k D) (r ^ (-k) * (dD r - k / r * D r)) r := by
  convert (Real.hasDerivAt_rpow_const (p := -k) (Or.inl hr.ne')).mul h using 1
  · rfl
  rw [Real.rpow_sub_one hr.ne']
  field_simp
  ring

/-- The normal energy controls the derivative at every radius where a competitor
is available. The compression parameter can vary with the radius. -/
theorem lower_bound (hk : 0 < k) (hr : 0 < r) (h : HasDerivAt D (dD r) r)
    (hc : ∃ t ∈ Ioo 0 1, D r ≤ t ^ k * D r + shell k t * r * (dD r - N r)) :
    r ^ (-k) * N r ≤ deriv (normalized k D) r := by
  obtain ⟨t, ht, he⟩ := hc
  have hb := comparison hk ht he
  rw [(derivative hr h).deriv]
  apply mul_le_mul_of_nonneg_left _ (Real.rpow_pos_of_pos hr _).le
  field_simp
  linarith

/-- Pointwise differentiability is assumed at all interior radii. -/
theorem monotone (hk : 0 < k)
    (h : ∀ r ∈ Ioo 0 R, HasDerivAt D (dD r) r)
    (hn : ∀ r ∈ Ioo 0 R, 0 ≤ N r)
    (hc : ∀ r ∈ Ioo 0 R, ∃ t ∈ Ioo 0 1, D r ≤ t ^ k * D r + shell k t * r * (dD r - N r)) :
    MonotoneOn (normalized k D) (Ioo 0 R) := by
  apply Frequency.increasing (convex_Ioo _ _)
  intro r hr
  refine ⟨_, (derivative (k := k) hr.1 (h r hr)).differentiableAt.hasDerivAt, ?_⟩
  exact (mul_nonneg (Real.rpow_pos_of_pos hr.1 _).le (hn r hr)).trans
    (lower_bound hk hr.1 (h r hr) (hc r hr))

end NonLocalLib.Kernel.RadialEnergy
