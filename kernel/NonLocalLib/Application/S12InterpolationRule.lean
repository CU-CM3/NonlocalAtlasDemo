module

public import NonLocalLib.Application.S12InterpolationPhysical
public import NonLocalLib.Application.S12InterpolationReflections
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# S12 · Physical quadrature from a fixed unit stencil

Leng et al., arXiv:2001.00649v2 (2020), pp. 7–9.
Weights below are the bare quadrature weights. The physical
operator multiplies them by δ^d and by the scaled density
(2). The moment conditions are exactly (13) and (22)
on the unit ball. Sign symmetry includes the weights.
-/

@[expose] public section
noncomputable section

namespace NonLocalLib.Application.S12.Interpolation

open Set Filter Topology Function NonLocalLib.Kernel.CubicSpline
open scoped Classical

variable {ι : Type*} [DecidableEq ι] [Fintype ι]
variable {h x y z s : ι → ℝ} {i j : ι} {u v w : ScalarMap ι}
variable {Hmax B M : ℝ}

open MeasureTheory

variable {ν : Measure (ι → ℝ)}

open scoped NNReal ENNReal

variable {δ : ℝ} {ρ : ℝ → ℝ≥0} {κ : Type*} [Fintype κ]
variable {Z : κ → ι → ℝ} {ω : κ → ℝ≥0}

def unitMass (ρ : ℝ → ℝ≥0) (Z : κ → ι → ℝ) (ω : κ → ℝ≥0) (p : κ) :=
  ω p * ρ (Real.sqrt (lengthSq (Z p)))

def diagonalTest (i j : ι) (s : ι → ℝ) := s i^2 * s j^2 / lengthSq s

structure Rule (ρ : ℝ → ℝ≥0) (Z : κ → ι → ℝ) (ω : κ → ℝ≥0) : Prop where
  positive : ∀ p, 0 < ω p
  support : ∀ p, Real.sqrt (lengthSq (Z p)) ≤ 1
  signs : ∀ A : Set ι, ∃ σ : Equiv.Perm κ, ∀ p,
    Z (σ p) = reflected A (Z p) ∧ ω (σ p) = ω p
  second : (∑ p, (unitMass ρ Z ω p : ℝ) * lengthSq (Z p)) = dim ι
  diagonal : ∀ i j, (∑ p, (unitMass ρ Z ω p : ℝ) * diagonalTest i j (Z p)) =
    ∫ s in horizon ι 1, (ρ (Real.sqrt (lengthSq s)) : ℝ)*diagonalTest i j s

def site (δ : ℝ) (Z : κ → ι → ℝ) (p : κ) := δ • Z p

def mass (δ : ℝ) (ρ : ℝ → ℝ≥0) (Z : κ → ι → ℝ) (ω : κ → ℝ≥0) (p : κ) :=
  (Real.toNNReal δ)^Fintype.card ι * ω p *
    physical ι δ ρ (Real.sqrt (lengthSq (site δ Z p)))

def quadrature (δ : ℝ) (ρ : ℝ → ℝ≥0) (Z : κ → ι → ℝ) (ω : κ → ℝ≥0) :=
  atomic (site δ Z) (mass δ ρ Z ω)

omit [DecidableEq ι] [Fintype κ] in
theorem site_length (δ : ℝ) (Z : κ → ι → ℝ) (p : κ) :
    lengthSq (site δ Z p) = δ^2 * lengthSq (Z p) := by
  simp [site,lengthSq,mul_pow,Finset.mul_sum]

omit [DecidableEq ι] [Fintype κ] in
theorem site_radius (hd : 0 < δ) (Z : κ → ι → ℝ) (p : κ) :
    Real.sqrt (lengthSq (site δ Z p)) = δ * Real.sqrt (lengthSq (Z p)) := by
  rw [site_length,Real.sqrt_mul (sq_nonneg δ),Real.sqrt_sq hd.le]

omit [DecidableEq ι] [Fintype κ] in
theorem mass_scale (hd : 0 < δ) (ρ : ℝ → ℝ≥0) (Z : κ → ι → ℝ) (ω : κ → ℝ≥0) (p : κ) :
    (mass δ ρ Z ω p : ℝ)*δ^2 = (unitMass ρ Z ω p : ℝ) := by
  unfold mass unitMass physical
  rw [site_radius hd,mul_div_cancel_left₀ _ hd.ne']
  simp only [NNReal.coe_mul,NNReal.coe_div,NNReal.coe_pow,Real.coe_toNNReal _ hd.le,
    pow_add]
  field_simp

omit [DecidableEq ι] in
theorem quadrature_test (hd : 0 < δ) (ρ : ℝ → ℝ≥0) (Z : κ → ι → ℝ) (ω : κ → ℝ≥0)
    (f : ScalarMap ι) (hom : ∀ p, f (site δ Z p) = δ^2*f (Z p)) :
    (∫ s, f s ∂quadrature δ ρ Z ω) = ∑ p, (unitMass ρ Z ω p : ℝ)*f (Z p) := by
  rw [quadrature,atomic_formula]
  apply Finset.sum_congr rfl
  intro p _
  rw [hom,← mul_assoc,mass_scale hd]

omit [DecidableEq ι] in
theorem Rule.moment [Nonempty ι] (a : Rule ρ Z ω) (hd : 0 < δ) :
    Moment (quadrature δ ρ Z ω) :=
  positive_moment ((quadrature_test hd ρ Z ω lengthSq (site_length δ Z)).trans a.second)

omit [DecidableEq ι] in
theorem Rule.near (a : Rule ρ Z ω) (hd : 0 < δ) :
    ∀ᵐ s ∂quadrature δ ρ Z ω, ‖s‖ ≤ δ := by
  rw [quadrature,atomic,ae_finsetSum_measure_iff]
  intro p _
  apply Measure.ae_smul_measure
  have e := (length_sqrt (site δ Z p)).trans_eq (site_radius hd Z p)
  simpa using e.trans (mul_le_of_le_one_right hd.le (a.support p))

#print axioms Rule.moment

end NonLocalLib.Application.S12.Interpolation
