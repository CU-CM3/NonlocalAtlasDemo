module

public import Mathlib.Analysis.Normed.Group.Basic
public import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Reconstruction and collocation stability

A coefficient field, its reconstruction and its sampled load can live in three
different spaces. All rates and constants are explicit. This interface does
not assert mesh independence of those constants or a Poincaré inequality.
-/

public section
namespace NonLocalLib.Kernel.Stability

/-- A nonnegative penalty preserves coercivity of the principal energy. -/
theorem coercive_add {a b E P c n : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hP : 0 ≤ P) (hE : c * n ^ 2 ≤ E) :
    a * c * n ^ 2 ≤ a * E + b * P := by
  rw [mul_assoc]
  exact (mul_le_mul_of_nonneg_left hE ha).trans
    (le_add_of_nonneg_right (mul_nonneg hb hP))

/-- Compare a coercive quadratic form with a pairing bounded by two norms.
    The zero-norm case needs no division by the unknown. -/
theorem from_pairing {g p c k n r : ℝ}
    (hn : 0 ≤ n) (hr : 0 ≤ r) (hk : 0 < k)
    (galerkin : c * n ^ 2 ≤ g) (compare : g ≤ k * p) (dual : p ≤ n * r) :
    (c / k) * n ≤ r := by
  rcases hn.eq_or_lt with h | h
  · simpa [← h] using hr
  rw [div_mul_eq_mul_div, div_le_iff₀ hk]
  apply le_of_mul_le_mul_right _ h
  nlinarith only [galerkin, compare, mul_le_mul_of_nonneg_left dual hk.le]

variable {V X Y : Type*} [NormedAddCommGroup V] [NormedAddCommGroup X] [NormedAddCommGroup Y]

/-- Stability bounds the distance between reconstructions even when the
coefficient map has a nontrivial null space. -/
theorem difference (R : V →+ X) (A : V →+ Y) {c : ℝ} (hc : 0 < c)
    (stable : ∀ w, c * ‖R w‖ ≤ ‖A w‖) (p z : V) :
    ‖R p - R z‖ ≤ ‖A p - A z‖ / c := by
  have h := stable (p - z)
  rwa [map_sub, map_sub, mul_comm, ← le_div_iff₀ hc] at h

/-- Reconstructed solutions are unique for a given right hand side. -/
theorem unique (R : V →+ X) (A : V →+ Y) {c : ℝ} (hc : 0 < c)
    (stable : ∀ w, c * ‖R w‖ ≤ ‖A w‖) {p z : V} (same : A p = A z) :
    R p = R z := by
  have h := difference R A hc stable p z
  simpa [same, sub_eq_zero] using h

/-- Includes both the consistency defect and the algebraic solver residual.
    No operation of A on an exact solution in X is required. -/
theorem inexact (R : V →+ X) (A : V →+ Y) (u : X) (p z : V) (f : Y)
    {c I J S : ℝ} (hc : 0 < c) (stable : ∀ w, c * ‖R w‖ ≤ ‖A w‖)
    (interp : ‖u - R p‖ ≤ I) (consistency : ‖A p - f‖ ≤ J)
    (residual : ‖f - A z‖ ≤ S) :
    ‖u - R z‖ ≤ I + (J + S) / c := by
  have h := (norm_sub_le_norm_sub_add_norm_sub (A p) f (A z)).trans
    (add_le_add consistency residual)
  apply (norm_sub_le_norm_sub_add_norm_sub u (R p) (R z)).trans
  exact add_le_add interp ((difference R A hc stable p z).trans
    (div_le_div_of_nonneg_right h hc.le))

/-- Transfer interpolation and consistency estimates through an exact solve. -/
theorem reconstruction (R : V →+ X) (A : V →+ Y) (u : X) (p z : V) (f : Y)
    {c I J : ℝ} (hc : 0 < c) (stable : ∀ w, c * ‖R w‖ ≤ ‖A w‖)
    (solve : A z = f) (interp : ‖u - R p‖ ≤ I) (consistency : ‖A p - f‖ ≤ J) :
    ‖u - R z‖ ≤ I + J / c := by
  have h := inexact R A u p z f hc stable interp consistency
    (show ‖f - A z‖ ≤ 0 by simp [solve])
  simpa only [add_zero] using h

/-- Errors may decay with unrelated scales (e.g. horizon and mesh).
    The model and discretization constants may also differ. -/
theorem two_scales (R : V →+ X) (A : V →+ Y) (u : X) (p z : V) (f g : Y)
    {c I J L h δ : ℝ} (hc : 0 < c) (stable : ∀ w, c * ‖R w‖ ≤ ‖A w‖)
    (solve : A z = f) (interp : ‖u - R p‖ ≤ I * h)
    (grid : ‖A p - g‖ ≤ J * h) (model : ‖g - f‖ ≤ L * δ) :
    ‖u - R z‖ ≤ (I + J / c) * h + L / c * δ := by
  have defect := (norm_sub_le_norm_sub_add_norm_sub (A p) g f).trans (add_le_add grid model)
  refine (reconstruction R A u p z f hc stable solve interp defect).trans_eq ?_
  ring

end NonLocalLib.Kernel.Stability
