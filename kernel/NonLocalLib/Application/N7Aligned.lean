module

public import NonLocalLib.Application.N7Assembly
public import Mathlib.MeasureTheory.Measure.Typeclasses.NullSingletonClass
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# N7 · Aligned piecewise affine approximation in one dimension

For the mesh in Theorem 4.3 every cell lies in one regular interval.
The local H² input consists of the absolutely continuous representative
of the first derivative and its square-integrable weak derivative.
No inverse inequality, interpolation error or mesh-independent coercivity
factor is assumed. Only the Galerkin identity with a single affine test
(the nodal interpolant minus the computed field) is used.
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.N7.Aligned
open Set MeasureTheory Filter NonLocalLib.Kernel.SupportedShift

lemma moment_pos (μ : Measure ℝ) [IsProbabilityMeasure μ] [NullSingletonClass μ]
    (s : ∀ᵐ z ∂μ, |z| ≤ 1) : 0 < moment μ := by
  have j : Integrable (fun z : ℝ => z^2) μ := by
    refine (integrable_const (1:ℝ)).mono' (continuous_id.pow 2).aestronglyMeasurable ?_
    filter_upwards [s] with z h
    rw [Real.norm_of_nonneg (sq_nonneg _),← sq_abs]
    exact (pow_le_pow_left₀ (abs_nonneg _) h 2).trans_eq (one_pow 2)
  refine lt_of_le_of_ne (show 0 ≤ moment μ from integral_nonneg fun _ => sq_nonneg _) ?_
  intro zero
  have e := (integral_eq_zero_iff_of_nonneg (fun z => sq_nonneg z) j).mp zero.symm
  have n : ∀ᵐ z ∂μ, z ≠ (0:ℝ) := by simp [ae_iff]
  obtain ⟨z,h,k⟩ := (e.and n).exists
  exact (pow_ne_zero 2 k) h

def factor (μ : Measure ℝ) (R : ℝ) :=
  36 / moment μ + R^2 * (50 + 48 * (36 / moment μ))

lemma together {E D W C R h : ℝ}
    (a : E ≤ C * (h^4*W))
    (b : h^2 * D ≤ R^2 * (50*h^4*W + 48*E)) :
    E + h^2*D ≤ (C + R^2*(50 + 48*C)) * h^4 * W := by
  linarith only [a,b,mul_le_mul_of_nonneg_left a (sq_nonneg R)]

lemma root_bound {E D W C h : ℝ} (e : 0 ≤ E) (d : 0 ≤ D) (w : 0 ≤ W)
    (c : 0 ≤ C) (a : E + h^2*D ≤ C*h^4*W) :
    Real.sqrt E + h*Real.sqrt D ≤ Real.sqrt (2*C) * h^2 * Real.sqrt W := by
  apply le_of_sq_le_sq _ (by positivity)
  calc
    _ ≤ 2 * ((Real.sqrt E)^2 + (h*Real.sqrt D)^2) := by
      linarith only [sq_nonneg (Real.sqrt E - h*Real.sqrt D)]
    _ = 2 * (E + h^2 * D) := by rw [mul_pow,Real.sq_sqrt e,Real.sq_sqrt d]
    _ ≤ 2 * (C * h^4 * W) := mul_le_mul_of_nonneg_left a (by norm_num)
    _ = _ := by
      rw [mul_pow,mul_pow,Real.sq_sqrt w,Real.sq_sqrt (by positivity : 0 ≤ 2*C)]
      ring

-- claim: N7-result-3@1
/-- Theorem 4.3, (4.6). On the interface-fitted cells use the H²
representatives of u, their P1 nodal interpolant p and the Galerkin
solution g with local slopes A. The last square root is the broken
second-derivative seminorm. The prefactor uses the second moment
of the fixed unit-mass kernel and the mesh regularity constant only. -/
theorem estimate {ι : Type*} [Fintype ι] {h R : ℝ} (m : Grid ι h R)
    {f g p : ℝ → ℝ} {d w : ι → ℝ → ℝ} {A B : ι → ℝ}
    (a : m.Data f g p d w A B) (μ : Measure ℝ) [IsProbabilityMeasure μ] [NullSingletonClass μ]
    (s : ∀ᵐ z ∂μ, |z| ≤ 1) (orth : Orthogonal μ (f-g) (f-p)) :
    Real.sqrt (massSq volume (f-g)) +
      h * Real.sqrt (m.piecewise (fun j t => d j t - A j)) ≤
      Real.sqrt (2 * factor μ R) * h^2 * Real.sqrt (m.piecewise w) := by
  have pos := moment_pos μ s
  have k : 0 < 36 / moment μ := by positivity
  have q : 0 ≤ factor μ R := by unfold factor; positivity
  have nonneg (u : ι → ℝ → ℝ) : 0 ≤ m.piecewise u :=
    Finset.sum_nonneg fun j _ => size_pos _ (m.pos j).le
  obtain ⟨r,t⟩ := a.approx
  have b := (best μ a.error a.interp orth s pos).trans (mul_le_mul_of_nonneg_left r k.le)
  exact root_bound (integral_nonneg fun _ => sq_nonneg _) (nonneg _) (nonneg _) q (together b t)

#print axioms estimate
end NonLocalLib.Application.N7.Aligned
