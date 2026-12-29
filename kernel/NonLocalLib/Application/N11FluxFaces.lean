module
public import NonLocalLib.Application.N11Divergence
public import NonLocalLib.Application.N11FluxTail
public import NonLocalLib.Application.N11InteriorBump
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# N11 · Identifying the boundary flux on unpaired facets
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.N11.Critical.Triangulation
open MeasureTheory Filter Topology Set Metric
open scoped ENNReal NNReal RealInnerProductSpace
open NonLocalLib.Kernel.Slicing
open scoped ContDiff
variable {d : ℕ} {x y : Space d} {t : ℝ}
variable {ι : Type*} {C hmin h : ℝ} {φ : ι → Space d → ℝ}
    (m : Triangulation φ t C hmin h)
variable {σ : Type*} [Fintype σ] {P : ∀ i, Faces (m.T i) σ} (M : Interfaces P)
open Normal

variable {b : ContDiffBump x}

omit [Fintype σ] in
theorem bare_on_piece (hb : m.inside b) (e : Space d) (i) (j : σ) :
    IntegrableOn (bare e t x) ((P i).piece j) (area ((P i).n j) ((P i).level j)) := by
  refine ((P i).on_piece (m.compact i) j (smooth e t b).continuous).congr_fun ?_ ((P i).meas j)
  exact fun y hy => regular_outside e t b (hb.2 i y ((P i).boundary j hy)).le

theorem exterior_faces [NeZero d] (ht : 0 < t) (h₂ : t < 2) (hb : m.inside b)
    {e : Space d} (he : ‖e‖ = 1) :
    (∫ y in m.bodyᶜ, Normal.slope e t b y) = ∑ u ∈ M.outer, Interfaces.term P e (bare e t x) u := by
  have h₁ := exterior_component he (regular_slope e t b) (regular_zero he ht b)
    (slope_integrable he ht h₂ b) m.compact m.convex m.separated
  have h₂' := M.boundary_sum he m.compact m.convex m.cell_interior
    (bare_measurable e t x) (m.bare_on_piece hb e)
  refine h₁.trans (Eq.trans ?_ h₂')
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [component,component]
  exact integral_congr_ae (Eventually.of_forall (inward_congr he (m.compact i)
    (fun y hy => regular_outside e t b (hb.2 i y hy).le)))

omit [Fintype σ] in
theorem normal_sum (hb : m.inside b) (u : Fin m.count × σ) :
    ∑ i : Fin d, Interfaces.term P (dir i) (bare (dir i) t x) u =
    ∫ y in (P u.1).piece u.2, ⟪(P u.1).n u.2,x-y⟫ /
      dist x y ^ ((d:ℝ)+t) ∂area ((P u.1).n u.2) ((P u.1).level u.2) := by
  let n := (P u.1).n u.2
  have hi (i : Fin d) := (m.bare_on_piece (P:=P) hb (dir i) u.1 u.2).const_mul ⟪n,dir i⟫
  simp only [Interfaces.term,← integral_const_mul]
  rw [← integral_finsetSum _ (fun i _ => hi i)]
  apply integral_congr_ae
  filter_upwards with y
  simp only [bare,← mul_assoc,kernel_eq]
  rw [← Finset.sum_mul,contraction,div_eq_mul_inv]

def flux (x : Space d) := ∑ u ∈ M.outer,
    ∫ y in (P u.1).piece u.2, ⟪(P u.1).n u.2,x-y⟫ /
      dist x y ^ ((d:ℝ)+t) ∂area ((P u.1).n u.2) ((P u.1).level u.2)

#print axioms bare_on_piece
#print axioms exterior_faces
#print axioms normal_sum

end NonLocalLib.Application.N11.Critical.Triangulation
