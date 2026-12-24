module

public import NonLocalLib.Application.H7
public import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring

/-!
# H7 · Projected data and the two L1 resolvent kernels

Jin, Lazarov and Zhou, UCL revised manuscript (2014), PDF pp. 5,
14–15 and 19. Estimates are separated from construction of the
discrete operators and contour deformation.
-/

public section
namespace NonLocalLib.Application.H7Kernels
open NonLocalLib.Kernel.SectorIntegral NonLocalLib.Application.H7 Real
open scoped RealInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {z : SectorPart E} {θ t α σ C h : ℝ}

-- claim: H7-t2-1@1
/-- A conditional spatial estimate for both cases. Assume a
parametrized error contour and a uniform elliptic error prefactor
C h². With σ = α for Ritz data or σ = 0 for L² data, integrate
both rays and the connecting arc to obtain the time exponent.
The finite-element resolvent bound is an input. -/
theorem space_sector {u w y : E}
    (hl : π/2 < θ) (hr : θ < π) (ht : 0 < t)
    (ha : 0 < α) (ha' : α < 1) (hs : σ = α ∨ σ = 0)
    (hz : Controlled z (-cos θ) θ t 1 (π / (1 * sin θ)) (α-σ) (C*h^2*‖y‖) 0)
    (he : u-w = z.value θ) :
    ‖u-w‖ ≤ factor (-cos θ) θ 1 * C * (h^2 * t^(σ-α)) * ‖y‖ := by
  have g := sector hl hr ht (show (0:ℝ) < 1 by norm_num)
  have hq : α-σ ≤ 1 := by rcases hs with rfl | rfl <;> linarith
  have hf : factor (-cos θ) θ (α-σ) = factor (-cos θ) θ 1 := by
    simp [factor, max_eq_right hq]
  have hbound := hz.bound g
  rw [hf, neg_sub, pow_zero, one_mul] at hbound
  rw [he]
  exact hbound.trans_eq (by ring)

#print axioms space_sector

variable {R : Type*} [NormedRing R] [NormedSpace ℂ R]
  {A B a b : ℂ} {P Q : R} {τ : ℝ}

/-- A norm estimate for the resolvent identity with scalar shift.
R can be a noncommutative operator ring. -/
theorem resolvent_difference (hr : P - Q = (B-A) • (Q * P)) :
    ‖P-Q‖ ≤ ‖B-A‖ * ‖Q‖ * ‖P‖ := by
  rw [hr, norm_smul, mul_assoc]
  exact mul_le_mul_of_nonneg_left (norm_mul_le _ _) (norm_nonneg _)

-- claim: H7-t3-1@1
/-- Nonsmooth-data kernel estimate used before (3.9). Write
A = z^α, B = χ₁(z), P and Q for the two resolvents, a and b
for the associated inverse time symbols. Assume the scalar defect
bounds and resolvent identity. The analytic symbol estimates and
the contour formula are not asserted here. -/
theorem rough_kernel (I : R)
    (hr : P-Q = (B-A) • (Q * P))
    (hP : ‖A‖ * ‖P‖ ≤ C)
    (hQ : ‖-I + B • Q‖ ≤ C)
    (hA : ‖a‖ * ‖B-A‖ * ‖Q‖ ≤ τ)
    (hB : ‖a-b‖ ≤ τ) :
    ‖a • (-I + A • P) - b • (-I + B • Q)‖ ≤ τ * (1 + 2*C) := by
  have sub : (-I + A • P) - (-I + B • Q) = A • (P-Q) + (A-B) • Q := by
    rw [smul_sub, sub_smul]
    abel
  have s := norm_add_le (A • (P-Q)) ((A-B) • Q)
  rw [norm_smul, norm_smul, norm_sub_rev A B] at s
  have bnd : ‖(-I + A • P) - (-I + B • Q)‖ ≤ ‖B-A‖ * ‖Q‖ * (1+C) := by
    rw [sub]
    apply s.trans
    linarith [mul_le_mul_of_nonneg_left (resolvent_difference hr) (norm_nonneg A),
      mul_le_mul_of_nonneg_left hP (mul_nonneg (norm_nonneg (B-A)) (norm_nonneg Q))]
  rw [show a • (-I + A • P) - b • (-I + B • Q) =
      a • ((-I + A • P) - (-I + B • Q)) + (a-b) • (-I + B • Q) by
        rw [smul_sub, sub_smul]; abel]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, norm_smul]
  have hc := (norm_nonneg _).trans hQ
  have ht := (norm_nonneg _).trans hB
  linarith [mul_le_mul_of_nonneg_left bnd (norm_nonneg a),
    mul_le_mul hB hQ (norm_nonneg _) ht,
    mul_le_mul_of_nonneg_right hA (show 0 ≤ 1+C by positivity)]

#print axioms rough_kernel

-- claim: H7-t3-2@1
/-- Smooth-data counterpart from Lemma 3.8. Bound the shifted
resolvent difference with D of order |z|^(−α) and τ proportional
to the mesh width. The argument assumes the symbol bounds and
isolates the gain D before contour integration. -/
theorem smooth_kernel {D : ℝ}
    (hr : P-Q = (B-A) • (Q * P))
    (hP : ‖P‖ ≤ D) (hQ : ‖Q‖ ≤ D)
    (hA : ‖a‖ * ‖B-A‖ * ‖Q‖ ≤ τ)
    (hB : ‖a-b‖ ≤ τ) :
    ‖a • P - b • Q‖ ≤ 2 * τ * D := by
  have h := resolvent_difference hr
  have ht := (norm_nonneg _).trans hB
  rw [show a • P - b • Q = a • (P-Q) + (a-b) • Q by rw [smul_sub, sub_smul]; abel]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, norm_smul]
  linarith [mul_le_mul_of_nonneg_left h (norm_nonneg a),
    mul_le_mul hA hP (norm_nonneg _) ht, mul_le_mul hB hQ (norm_nonneg _) ht]

#print axioms smooth_kernel

-- claim: H7-t4-1@1
/-- Galerkin argument for the time component of case (a) on
p. 19, valid also for a nonsymmetric form. Identify AₕRₕv with
the orthogonal projection of Av by testing against their difference.
Then integrate the regular-data contour bound. No spatial rate
for the one-sided elliptic problem is used or claimed. -/
theorem ritz_time {v w y p r u U : E} {s : ℝ}
    (V : Submodule ℝ E) (F : E → E → ℝ)
    (hp : p ∈ V) (hr : r ∈ V)
    (continuous_form : ∀ x ∈ V, F v x = ⟪y, x⟫)
    (ritz : ∀ x ∈ V, F w x = F v x)
    (disc : ∀ x ∈ V, ⟪r, x⟫ = F w x)
    (proj : ∀ x ∈ V, ⟪p, x⟫ = ⟪y, x⟫)
    (hl : π/2 < θ) (hu : θ < π) (ht : 0 < t) (hs : 0 < s)
    (ha : 0 < α) (hc : 0 ≤ C)
    (hz : Controlled z (-cos θ) θ t s (π/(s*sin θ)) (1-α) (C * ‖r‖) 1)
    (he : u - U = z.value θ) :
    r = p ∧ ‖u-U‖ ≤ factor (-cos θ) θ 1 * C * (s * t^(α-1)) * ‖y‖ := by
  have eq (x : E) (hx : x ∈ V) : ⟪r, x⟫ = ⟪y, x⟫ := by
    rw [disc x hx, ritz x hx, continuous_form x hx]
  have h : r = p := by
    have hx := V.sub_mem hr hp
    apply sub_eq_zero.mp
    apply (inner_self_eq_zero (𝕜 := ℝ)).mp
    rw [inner_sub_left, eq _ hx, proj _ hx, sub_self]
  have ho : ⟪r,y-r⟫ = 0 := by
    rw [inner_sub_right, real_inner_comm y r, eq r hr, sub_self]
  exact ⟨h, time_error hl hu ht hs ha.le hc ho hz he⟩

#print axioms ritz_time

end NonLocalLib.Application.H7Kernels
