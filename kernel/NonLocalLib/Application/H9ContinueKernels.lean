module

public import NonLocalLib.Application.H9ContinueWave
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# H9 · Normalizations of the contour integrands in (14) and (29)

The substitution ζ = exp(−τz) puts one factor τ outside the contour.
The identities below move it back into the integrand, use precisely
K and μ of (12),(15), and expand each corrected Taylor mode.
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.H9Continue
open Complex Finset
open scoped Real


variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  {M : Submodule ℂ (E × E)} {Q : ℂ → E →L[ℂ] E}
  {k n m N : ℕ} {α τ δ R θ : ℝ} {W AW f : ℕ → E} {F G : ℂ → E}
  {v Av u Au : E} {U AU g D : ℕ → E} {a c : ℕ → ℂ} {b : ℕ → ℕ → ℂ}
  {z : ℂ}

def mu (k : ℕ) (a : ℕ → ℂ) (z : ℂ) :=
  bdf k z * (z/(1-z) + correction k a z)

def kernel (α : ℝ) (Q : ℂ → E →L[ℂ] E) (d : ℂ) (x : E) :=
  d⁻¹ • Q (d^(α:ℂ)) x

def subModes (k m : ℕ) (τ : ℝ) (b : ℕ → ℕ → ℂ) (D : ℕ → E) (z : ℂ) :=
  ∑ i ∈ range m, ((τ:ℂ)^(i+2) *
    (moment (i+1) z / ((i+1).factorial:ℂ) + correction k (b (i+1)) z)) • D i

def waveModes (k m : ℕ) (τ : ℝ) (b : ℕ → ℕ → ℂ) (D : ℕ → E) (z : ℂ) :=
  ∑ i ∈ range m, ((τ:ℂ)^(i+1) *
    (bdf k z * moment (i+1) z / ((i+1).factorial:ℂ) + correction k (b (i+1)) z)) • D i

theorem subModes_eq (k m : ℕ) (τ : ℝ) (b : ℕ → ℕ → ℂ) (D : ℕ → E) (z : ℂ) :
    (τ:ℂ) • (taylorTransform τ m D z + startTransform τ k m 1 b D z) =
      subModes k m τ b D z := by
  unfold taylorTransform startTransform subModes
  rw [← Finset.sum_add_distrib,Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [taylorScale,smul_smul,smul_smul,← add_smul,smul_smul]
  congr 1
  ring

theorem waveModes_eq (k m : ℕ) (ht : 0 < τ) (b : ℕ → ℕ → ℂ) (D : ℕ → E) (z : ℂ) :
    (τ:ℂ) • (symbol k τ z • taylorTransform τ m D z + startTransform τ k m 0 b D z) =
      waveModes k m τ b D z := by
  unfold taylorTransform startTransform waveModes
  rw [Finset.smul_sum,← Finset.sum_add_distrib,Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [taylorScale,smul_smul,smul_smul,smul_smul,← add_smul,smul_smul,symbol]
  congr 1
  have hτ := ofReal_ne_zero.mpr ht.ne'
  field_simp
  ring

theorem response_eq (h : symbol k τ z ≠ 0) (α : ℝ) (Q : ℂ → E →L[ℂ] E)
    (x : E) : (τ:ℂ) • response k τ α Q z x =
    symbol k τ z • kernel α Q (symbol k τ z) ((τ:ℂ) • x) := by
  rw [kernel,smul_inv_smul₀ h,map_smul]
  rfl

theorem constant_eq (h : symbol k τ z ≠ 0) (ht : 0 < τ) (α : ℝ) (Q : ℂ → E →L[ℂ] E)
    (a : ℕ → ℂ) (Y : E) : (τ:ℂ) • response k τ α Q z (constantTransform k a Y z) =
      mu k a z • kernel α Q (symbol k τ z) Y := by
  rw [constantTransform,map_smul,kernel,smul_smul,smul_smul,mu,response,fractional]
  congr 1
  rw [← div_eq_mul_inv,eq_div_iff h]
  have hτ := ofReal_ne_zero.mpr ht.ne'
  unfold symbol
  field_simp

theorem differentiated_eq (h : symbol k τ z ≠ 0) (α : ℝ) (Q : ℂ → E →L[ℂ] E)
    (x : E) : (τ:ℂ) • response k τ α Q z (symbol k τ z • x) =
    (symbol k τ z)^2 • kernel α Q (symbol k τ z) ((τ:ℂ) • x) := by
  rw [map_smul,smul_comm (τ:ℂ),response_eq h,sq,mul_smul]

theorem velocity_eq (h : symbol k τ z ≠ 0) (α : ℝ) (Q : ℂ → E →L[ℂ] E)
    (c : ℕ → ℂ) (Y : E) : (τ:ℂ) • response k τ α Q z (velocityTransform τ k c Y z) =
    symbol k τ z • kernel α Q (symbol k τ z)
      (((moment 1 z + correction k c z)*(τ:ℂ)^2) • Y) := by
  rw [response_eq h,velocityTransform,smul_smul,smul_smul,sq,
    mul_comm (moment 1 z + correction k c z)]

#print axioms waveModes_eq

end NonLocalLib.Application.H9Continue
