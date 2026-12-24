module

public import NonLocalLib.Application.S12InterpolationAngular
public import NonLocalLib.Application.S12InterpolationRule
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# S12 · Exact angular moments for weighted quadrature

A sign change permutes the physical stencil and preserves
the effective mass at each site. The two-to-two moments
in (22) are homogeneous, and hence transfer from the unit
stencil to the physical horizon. These data suffice for all
entries of both tensors.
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

open scoped NNReal

variable {δ : ℝ} {ρ : ℝ → ℝ≥0} {κ : Type*} [Fintype κ]
variable {Z : κ → ι → ℝ} {ω : κ → ℝ≥0}

omit [DecidableEq ι] in
theorem Rule.invariance (a : Rule ρ Z ω) (δ : ℝ) :
    Invariant (quadrature δ ρ Z ω) := by
  intro A f
  obtain ⟨σ,c⟩ := a.signs A
  have y (p : κ) : site δ Z (σ p) = reflected A (site δ Z p) := by
    unfold site
    rw [(c p).1]
    funext i
    by_cases h : i ∈ A <;> simp [reflected,h]
  have e (p : κ) : mass δ ρ Z ω (σ p) = mass δ ρ Z ω p := by
    unfold mass
    rw [(c p).2,y,reflected_length]
  rw [quadrature,atomic_formula,atomic_formula]
  let g (p : κ) := (mass δ ρ Z ω p : ℝ) * f (site δ Z p)
  refine Eq.trans ?_ (Equiv.sum_comp σ g)
  apply Finset.sum_congr rfl
  intro p _
  unfold g
  rw [e,y]

omit [DecidableEq ι] [Fintype κ] in
theorem diagonal_scale (hd : 0 < δ) (Z : κ → ι → ℝ) (i j : ι) (p : κ) :
    diagonalTest i j (site δ Z p) = δ^2*diagonalTest i j (Z p) := by
  unfold diagonalTest
  rw [site_length]
  simp only [site,Pi.smul_apply,smul_eq_mul,mul_pow]
  rw [show δ^2*Z p i^2*(δ^2*Z p j^2) = δ^2*(δ^2*(Z p i^2*Z p j^2)) by ring,
    mul_div_mul_left _ _ (by positivity : δ^2 ≠ 0)]
  ring

omit [DecidableEq ι] in
theorem diagonal_entry (ν : Measure (ι → ℝ)) (i j : ι) :
    fourth ν i i j j = ∫ s, diagonalTest i j s ∂ν := by
  apply integral_congr_ae
  filter_upwards with s
  unfold diagonalTest
  ring

variable [Nonempty ι]

theorem Rule.angular (a : Rule ρ Z ω) (hd : 0 < δ) (hρ : Measurable ρ)
    (eq : normalized ι ρ) : Angular (quadrature δ ρ Z ω) := by
  apply angular_of_diagonal (a.invariance δ)
  intro i j
  rw [diagonal_entry,quadrature_test hd ρ Z ω _ (diagonal_scale hd Z i j),
    a.diagonal,← radial_formula hρ,← diagonal_entry]
  exact (radial_angular zero_lt_one hρ eq).diagonal i j

theorem Rule.bonds (a : Rule ρ Z ω) (hd : 0 < δ) (hρ : Measurable ρ)
    (eq : normalized ι ρ) : SymmetricBonds (quadrature δ ρ Z ω) δ :=
  ⟨a.moment hd,a.near hd,(a.invariance δ).flip,
    angular_covariance (a.moment hd) (a.angular hd hρ eq)⟩

#print axioms Rule.bonds
#print axioms Rule.angular

end NonLocalLib.Application.S12.Interpolation
