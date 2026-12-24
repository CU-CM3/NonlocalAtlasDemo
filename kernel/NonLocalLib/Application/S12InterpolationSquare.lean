module

public import NonLocalLib.Application.S12InterpolationGradientMatrix
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# S12 · The composite contribution is a sum of squares

The dilatation samples are retained throughout the
expanded stencil. Turning each outer gradient entry
around gives exactly the inner divergence at that site.
The sign of the resulting contribution is nonnegative.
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

variable {δ R H₀ K E : ℝ} {Ω : Set (ι → ℝ)}
variable {U V W F : Displacement ι}

variable {S : Finset (ι → ℤ)} {δ₀ : ℝ}

def appliedGradient (ν : Measure (ι → ℝ)) (h : ι → ℝ)
    (v : ScalarMap ι) (i : ι) (x : ι → ℝ) := gradOp ν i (RK h v) x

theorem transpose_row (m : Mesh h Hmax) (le : Hmax ≤ H₀) (hp : 0 ≤ H₀)
    (q : SymmetricBonds ν δ) (hd : 0 ≤ δ)
    (U : Displacement ι) (v : ScalarMap ι)
    (p : ι → ℤ) (r : ‖lattice h p‖ ≤ R) :
    (∑ i, U i (lattice h p) * (-appliedGradient ν h v i (lattice h p))) =
      ∑ k ∈ gridBox h (R+δ+2*H₀),
        (∑ i, gradientEntry ν h i k p * U i (lattice h p))*v (lattice h k) := by
  simp only [Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  rw [appliedGradient,gradient_sum (u := v) m q hd i p
      (fun y hy => local_expansion m le hp r y hy v),← Finset.sum_neg_distrib,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k _
  rw [gradient_skew q h i p k]
  ring

theorem transpose_gradient (m : Mesh h Hmax) (le : Hmax ≤ H₀) (hp : 0 ≤ H₀)
    (q : SymmetricBonds ν δ) (hd : 0 ≤ δ)
    (bounded : ∀ x ∈ Ω, ‖x‖ ≤ R) (a : SiteSet h Ω S) (z : InteriorArray h Ω U)
    (v : ScalarMap ι) :
    siteProduct h S U (-appliedGradient ν h v) =
      ∑ k ∈ gridBox h (R+δ+2*H₀),
        divergence ν (project h U) (lattice h k)*v (lattice h k) := by
  have row (p : S) := transpose_row m le hp q hd U v p (bounded _ ((a _).mp p.property))
  unfold siteProduct
  simp only [Pi.neg_apply,row]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro k _
  rw [inner_gradient_sum m q hd a z,Finset.sum_mul]

theorem grad_div_nonneg (m : Mesh h Hmax) (le : Hmax ≤ H₀) (hp : 0 ≤ H₀)
    (q : SymmetricBonds ν δ) (hd : 0 ≤ δ)
    (bounded : ∀ x ∈ Ω, ‖x‖ ≤ R) (a : SiteSet h Ω S) (z : InteriorArray h Ω U) :
    0 ≤ siteProduct h S U (-appliedGradient ν h (divergence ν (project h U))) := by
  rw [transpose_gradient m le hp q hd bounded a z]
  exact Finset.sum_nonneg fun _ _ => mul_self_nonneg _

#print axioms grad_div_nonneg

end NonLocalLib.Application.S12.Interpolation
