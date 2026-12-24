module

public import NonLocalLib.Application.S12InterpolationRates
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# S12 · Extent of dependence of each collocation row

At a fixed point each RK projection uses only coefficients
at max-norm distance ≤ 2 H₀. One bond or gradient row uses
distance ≤ δ + 2 H₀. The outer gradient thus needs at most
2 δ + 4 H₀ even with the projection of the dilatation.
This also gives row integrability for arbitrary grid values
by truncating at a different finite radius at each point.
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

open Metric

variable {α β : ℝ}

theorem reconstruct_near (m : Mesh h Hmax) (le : Hmax ≤ H₀) (hp : 0 ≤ H₀)
    (e : ∀ k, dist (lattice h k) x ≤ 2*H₀ → u (lattice h k) = v (lattice h k)) :
    RK h u x = RK h v x := by
  rw [RK_finite m,RK_finite m]
  apply Finset.sum_congr rfl
  intro k hk
  rw [e k (by rw [dist_comm,dist_eq_norm];exact neighbor_distance m le hp hk)]

theorem nearby_values (m : Mesh h Hmax) (le : Hmax ≤ H₀) (hp : 0 ≤ H₀)
    (hd : 0 ≤ δ)
    (e : ∀ k, dist (lattice h k) x ≤ δ+2*H₀ → u (lattice h k) = v (lattice h k))
    (hs : ‖s‖ ≤ δ) :
    RK h u (x+s) = RK h v (x+s) ∧ RK h u (x-s) = RK h v (x-s) ∧ RK h u x = RK h v x := by
  have a (y : ι → ℝ) (hy : dist y x ≤ δ) : RK h u y = RK h v y := by
    apply reconstruct_near m le hp
    intro k hk
    exact e k ((dist_triangle _ y _).trans ((add_le_add hk hy).trans_eq (add_comm _ _)))
  refine ⟨a _ ?_,a _ ?_,a _ (by rw [dist_self];exact hd)⟩
  · simpa only [dist_eq_norm,add_sub_cancel_left] using hs
  · simpa only [dist_eq_norm,sub_right_comm x s x,sub_self,zero_sub,norm_neg] using hs

theorem rows_near (m : Mesh h Hmax) (le : Hmax ≤ H₀) (hp : 0 ≤ H₀)
    (q : SymmetricBonds ν δ) (hd : 0 ≤ δ)
    (e : ∀ k, dist (lattice h k) x ≤ δ+2*H₀ → u (lattice h k) = v (lattice h k))
    (i j : ι) :
    gradRow i (RK h u) x =ᵐ[ν] gradRow i (RK h v) x ∧
    pairRow i j (RK h u) x =ᵐ[ν] pairRow i j (RK h v) x := by
  constructor <;> filter_upwards [q.near] with s hs
  · obtain ⟨a,_,c⟩ := nearby_values m le hp hd e hs
    rw [gradRow,gradRow,inc,inc,a,c]
  obtain ⟨a,b,c⟩ := nearby_values m le hp hd e hs
  rw [pairRow,pairRow,a,b,c]

theorem grad_near (m : Mesh h Hmax) (le : Hmax ≤ H₀) (hp : 0 ≤ H₀)
    (q : SymmetricBonds ν δ) (hd : 0 ≤ δ)
    (e : ∀ k, dist (lattice h k) x ≤ δ+2*H₀ → u (lattice h k) = v (lattice h k))
    (i : ι) : gradOp ν i (RK h u) x = gradOp ν i (RK h v) x :=
  integral_congr_ae (rows_near m le hp q hd e i i).1

theorem operator_near (m : Mesh h Hmax) (le : Hmax ≤ H₀) (hp : 0 ≤ H₀)
    (q : SymmetricBonds ν δ) (hd : 0 ≤ δ)
    (e : ∀ j k, dist (lattice h k) x ≤ 2*δ+4*H₀ → U j (lattice h k) = V j (lattice h k))
    (α β : ℝ) (i : ι) :
    projectedOp ν h α β U i x = projectedOp ν h α β V i x := by
  unfold projectedOp
  congr 2
  · apply Finset.sum_congr rfl
    intro j _
    have a (k) (hk : dist (lattice h k) x ≤ δ+2*H₀) :=
      e j k (by linarith only [hk,hp,hd])
    exact integral_congr_ae (rows_near m le hp q hd a i j).2
  apply grad_near m le hp q hd _ i
  intro k hk
  apply Finset.sum_congr rfl
  intro j _
  apply grad_near m le hp q hd _ j
  intro l hl
  apply e j l
  linarith only [hk,hl,dist_triangle (lattice h l) (lattice h k) x]

theorem arbitrary_integrable (m : Mesh h Hmax) (le : Hmax ≤ H₀) (hp : 0 ≤ H₀)
    (q : SymmetricBonds ν δ) (hd : 0 ≤ δ) (u : ScalarMap ι) (i j : ι) (x : ι → ℝ) :
    Integrable (gradRow i (RK h u) x) ν ∧ Integrable (pairRow i j (RK h u) x) ν := by
  let A := closedBall x (δ+2*H₀)
  let V : Displacement ι := fun _ => A.indicator u
  have z : InteriorArray h A V := fun _ _ hx => indicator_of_notMem hx u
  have bounded (y) (hy : y ∈ A) : ‖y‖ ≤ δ+2*H₀+‖x‖ := by
    have t := dist_triangle y x 0
    rw [dist_zero_right,dist_zero_right] at t
    exact t.trans (add_le_add (mem_closedBall.mp hy) le_rfl)
  have b := array_rows m q.toMoment bounded z
  have e (k) (hk : dist (lattice h k) x ≤ δ+2*H₀) :
      A.indicator u (lattice h k) = u (lattice h k) := indicator_of_mem (mem_closedBall.mpr hk) u
  obtain ⟨g,p⟩ := rows_near m le hp q hd e i j
  exact ⟨(b.inner i x).congr g,(b.pair i j x).congr p⟩

theorem arbitrary_rows (m : Mesh h Hmax) (le : Hmax ≤ H₀) (hp : 0 ≤ H₀)
    (q : SymmetricBonds ν δ) (hd : 0 ≤ δ) (U : Displacement ι) :
    Rows ν h U :=
  ⟨fun i j x => (arbitrary_integrable m le hp q hd (U j) i j x).2,
   fun j x => (arbitrary_integrable m le hp q hd (U j) j j x).1,
   fun i x => (arbitrary_integrable m le hp q hd (divergence ν (project h U)) i i x).1⟩

#print axioms operator_near
#print axioms arbitrary_rows

end NonLocalLib.Application.S12.Interpolation
