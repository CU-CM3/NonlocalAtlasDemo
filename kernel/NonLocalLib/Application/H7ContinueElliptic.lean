module

public import NonLocalLib.Application.H7ContinueGalerkin
public import NonLocalLib.Application.H7ContinueCompact
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# H7 · Elliptic duality on conforming spaces

The independent spatial input is an energy approximation property
for the stationary Poisson problem. We prove the L² inverse error
by Galerkin orthogonality and duality. No parabolic error, smoothing
estimate, or fractional evolution estimate occurs in this input.
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.H7Continue
open Real
open scoped RealInnerProductSpace

variable {H E G : Type*}
  [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup G] [InnerProductSpace ℝ G]
  {S : H →L[ℝ] H} {ι : E →ₗᵢ[ℝ] H} {grad : H → G} {A : E →ₗ[ℝ] E}
  {P J : H →ₗ[ℝ] E} {C h : ℝ}

/-- S is the weak Dirichlet inverse. P is the orthogonal projection
into the trial space and J is the Galerkin inverse applied to the
load. The final field is the first-order energy approximation
estimate for Poisson solutions, independent of time. -/
structure Conforming (S : H →L[ℝ] H) (ι : E →ₗᵢ[ℝ] H) (grad : H → G)
    (A : E →ₗ[ℝ] E) (P J : H →ₗ[ℝ] E) (C h : ℝ) : Prop where
  compact : IsCompactOperator S
  injective : Function.Injective S
  weak : ∀ x y, ⟪x,S y⟫ = ⟪grad (S x),grad (S y)⟫
  test : ∀ x y, ⟪x,ι y⟫ = ⟪grad (S x),grad (ι y)⟫
  stiffness : Galerkin ι grad A
  project : ∀ x y, ⟪P x,y⟫ = ⟪x,ι y⟫
  inverse : ∀ x, A (J x) = P x
  constant : 0 ≤ C
  mesh : 0 < h
  approximate : ∀ x, ∃ z, ‖grad (S x)-grad (ι z)‖ ≤ C * h * ‖x‖

theorem Conforming.positive (g : Conforming S ι grad A P J C h) : Inverse S where
  compact := g.compact
  injective := g.injective
  symmetric := by
    intro x y
    change ⟪S x,y⟫ = ⟪x,S y⟫
    rw [real_inner_comm y (S x),g.weak,g.weak,real_inner_comm]
  nonnegative := by
    intro x
    rw [real_inner_comm x (S x),g.weak,real_inner_self_eq_norm_sq]
    exact sq_nonneg _

theorem Conforming.ritz (g : Conforming S ι grad A P J C h) (x : H) (y : E) :
    ⟪grad (ι (J x)),grad (ι y)⟫ = ⟪grad (S x),grad (ι y)⟫ := by
  rw [← g.stiffness,g.inverse,g.project,g.test]

theorem Conforming.energy (g : Conforming S ι grad A P J C h) (x : H) :
    ‖grad (S x)-grad (ι (J x))‖ ≤ C * h * ‖x‖ := by
  obtain ⟨z,hz⟩ := g.approximate x
  let r := grad (S x)-grad (ι (J x))
  have he (y : E) : ⟪r,grad (ι y)⟫ = 0 := by
    rw [show r = _ from rfl,inner_sub_left,g.ritz,sub_self]
  have hx : ⟪r,grad (S x)-grad (ι z)⟫ = ‖r‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq,inner_sub_right,he,sub_zero]
    conv => rhs; arg 3; unfold r
    rw [inner_sub_right,he,sub_zero]
  refine le_trans ?_ hz
  rcases (norm_nonneg r).eq_or_lt with hh|hh
  · change ‖r‖ ≤ _
    rw [← hh]
    exact norm_nonneg _
  apply (mul_le_mul_iff_right₀ hh).mp
  rw [← sq,← hx]
  exact (le_abs_self _).trans (abs_real_inner_le_norm _ _)

theorem Conforming.elliptic (g : Conforming S ι grad A P J C h) (x : H) :
    ‖S x-ι (J x)‖ ≤ C^2 * h^2 * ‖x‖ := by
  let y := S x-ι (J x)
  have hd : ‖y‖ ^ 2 =
      ⟪grad (S y)-grad (ι (J y)),grad (S x)-grad (ι (J x))⟫ := by
    have he (z : E) : ⟪grad (ι z),grad (S x)-grad (ι (J x))⟫ = 0 := by
      rw [real_inner_comm,inner_sub_left,g.ritz,sub_self]
    rw [inner_sub_left,he,sub_zero,inner_sub_right,← g.weak,← g.test,
      ← inner_sub_right,real_inner_self_eq_norm_sq]
  change ‖y‖ ≤ _
  rcases (norm_nonneg y).eq_or_lt with hy|hy
  · rw [← hy]
    positivity
  apply (mul_le_mul_iff_right₀ hy).mp
  rw [← sq,hd]
  refine ((le_abs_self _).trans (abs_real_inner_le_norm _ _)).trans ?_
  refine (mul_le_mul (g.energy y) (g.energy x) (norm_nonneg _)
    ((norm_nonneg _).trans (g.energy y))).trans_eq ?_
  ring

theorem Conforming.projection_error (g : Conforming S ι grad A P J C h) (x : H) :
    ‖S x-ι (P (S x))‖ ≤ C^2 * h^2 * ‖x‖ := by
  let r := S x-ι (P (S x))
  have he (y : E) : ⟪r,ι y⟫ = 0 := by
    unfold r
    rw [inner_sub_left,ι.inner_map_map,g.project,sub_self]
  have hx : ⟪r,S x-ι (J x)⟫ = ‖r‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq,inner_sub_right,he,sub_zero]
    conv => rhs; arg 3; unfold r
    rw [inner_sub_right,he,sub_zero]
  refine le_trans ?_ (g.elliptic x)
  rcases (norm_nonneg r).eq_or_lt with hh|hh
  · change ‖r‖ ≤ _
    rw [← hh]
    exact norm_nonneg _
  apply (mul_le_mul_iff_right₀ hh).mp
  rw [← sq,← hx]
  exact (le_abs_self _).trans (abs_real_inner_le_norm _ _)

def spatialDefect (S : H →L[ℝ] H) (P J : H →ₗ[ℝ] E) : H →ₗ[ℝ] E :=
  P.comp S.toLinearMap - J

theorem Conforming.defect_bound (g : Conforming S ι grad A P J C h) (x : H) :
    ‖spatialDefect S P J x‖ ≤ C^2 * h^2 * ‖x‖ := by
  refine le_trans (projection_bound (ι := ι) ?_) (g.elliptic x)
  intro e
  change ⟪P (S x)-J x,e⟫ = _
  rw [inner_sub_left,g.project,inner_sub_left,ι.inner_map_map]

#print axioms Conforming.elliptic
#print axioms Conforming.defect_bound

end NonLocalLib.Application.H7Continue
