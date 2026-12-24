module

public import NonLocalLib.Application.S12InterpolationSkew
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# S12 · Finite representation of the gradient operator

Only the sites within the horizon plus the RK support
can enter at an interior center. In particular, computing
the outer gradient does not impose a zero exterior
condition on the intermediate dilatation.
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

variable {T : Finset (ι → ℤ)}

theorem local_expansion (m : Mesh h Hmax) (le : Hmax ≤ H₀) (hp : 0 ≤ H₀)
    (r : ‖x‖ ≤ R) (y : ι → ℝ) (hy : ‖y-x‖ ≤ δ) (u : ScalarMap ι) :
    RK h u y = ∑ k ∈ gridBox h (R+δ+2*H₀), shape h k y * u (lattice h k) := by
  apply tsum_eq_sum
  intro k hk
  have g : k ∉ rectangle h y := by
    intro e
    apply hk
    apply in_gridBox m
    have a := neighbor_distance m le hp e
    have b := norm_sub_le y (y-lattice h k)
    rw [sub_sub_cancel] at b
    have c := norm_add_le (y-x) x
    rw [sub_add_cancel] at c
    linarith only [a,b,c,r,hy]
  rw [zero_outside m.pos g,zero_mul]

theorem gradient_sum (m : Mesh h Hmax) (q : SymmetricBonds ν δ) (hd : 0 ≤ δ)
    (i : ι) (p : ι → ℤ) (e : ∀ y, ‖y-lattice h p‖ ≤ δ →
      RK h u y = ∑ k ∈ T, shape h k y * u (lattice h k)) :
    gradOp ν i (RK h u) (lattice h p) =
      ∑ k ∈ T, gradientEntry ν h i p k * u (lattice h k) := by
  let g (k : ι → ℤ) (s : ι → ℝ) :=
    gradRow i (shape h k) (lattice h p) s * u (lattice h k)
  have b (k : ι → ℤ) (_ : k ∈ T) : Integrable (g k) ν :=
    (gradient_entry_integrable m q.toMoment i k _).mul_const _
  have f : gradRow i (RK h u) (lattice h p) =ᵐ[ν] fun s => ∑ k ∈ T, g k s := by
    filter_upwards [q.near] with s hs
    rw [gradRow,inc,e _ (by simpa using hs),e _ (by simpa using hd),
      ← Finset.sum_sub_distrib,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro k _
    unfold g gradRow inc
    ring
  rw [gradOp,integral_congr_ae f,integral_finsetSum _ b]
  apply Finset.sum_congr rfl
  intro k _
  exact integral_mul_const _ _

theorem inner_gradient_sum (m : Mesh h Hmax) (q : SymmetricBonds ν δ) (hd : 0 ≤ δ)
    (a : SiteSet h Ω S) (z : InteriorArray h Ω U) (p : ι → ℤ) :
    divergence ν (project h U) (lattice h p) =
      ∑ k : S, ∑ j, gradientEntry ν h j p k * U j (lattice h k) := by
  rw [divergence,Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  have e := gradient_sum (u := U j) (T := S) m q hd j p (fun y _ => finite_RK a z j y)
  rw [← Finset.sum_attach S] at e
  exact e

#print axioms inner_gradient_sum

end NonLocalLib.Application.S12.Interpolation
