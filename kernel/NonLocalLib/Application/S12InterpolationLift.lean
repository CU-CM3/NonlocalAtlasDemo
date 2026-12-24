module

public import NonLocalLib.Application.S12InterpolationSystem
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# S12 · Solving with prescribed exterior coefficients

Prescribed extension data are imposed at grid sites only.
Uniqueness holds for every sampled coefficient, and hence
for the reconstructed displacement at every physical point.
No uniqueness is claimed for an arbitrary off-grid
representative of a coefficient array.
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

variable {α β : ℝ}

structure Solved (ν : Measure (ι → ℝ)) (h : ι → ℝ) (Ω : Set (ι → ℝ))
    (α β : ℝ) (U F V : Displacement ι) : Prop where
  exterior : ExteriorMatch h Ω U V
  equations : Collocation ν h Ω α β V F
  unique : ∀ W, ExteriorMatch h Ω U W → Collocation ν h Ω α β W F →
    (∀ i k, V i (lattice h k) = W i (lattice h k)) ∧ project h V = project h W

theorem lift_difference (m : Mesh h Hmax) (q : Moment ν)
    (bounded : ∀ x ∈ Ω, ‖x‖ ≤ R) (r : Rows ν h U)
    (z : ExteriorMatch h Ω U V) (α β : ℝ) :
    projectedOp ν h α β (U-V) = projectedOp ν h α β U - projectedOp ν h α β V := by
  have e := projected_subtract m r (array_rows m q bounded z.homogeneous) α β
  rw [sub_sub_cancel] at e
  rw [e,sub_sub_cancel]

theorem prescribed_unique (m : Mesh h Hmax) (le : Hmax ≤ H₀) (hp : 0 ≤ H₀)
    (hr : 0 ≤ R) (bounded : ∀ x ∈ Ω, ‖x‖ ≤ R)
    (q : SymmetricBonds ν δ) (hd : 0 ≤ δ)
    (ha : 0 < α) (hb : 0 ≤ β) (r : Rows ν h U)
    (z : ExteriorMatch h Ω U V) (p : Collocation ν h Ω α β V F) :
    Solved ν h Ω α β U F V := by
  obtain ⟨S,g⟩ := sites_exist m bounded
  refine ⟨z,p,?_⟩
  intro W y t
  have e : readout h S (-projectedOp ν h α β (U-V)) =
      readout h S (-projectedOp ν h α β (U-W)) := by
    rw [lift_difference m q.toMoment bounded r z,lift_difference m q.toMoment bounded r y]
    apply (readout_eq g).mpr
    intro i k hx
    simp only [Pi.neg_apply,Pi.sub_apply]
    rw [neg_injective ((p i k hx).trans (t i k hx).symm)]
  have a := trial_unique m le hp hr bounded q hd g z.homogeneous y.homogeneous ha hb e
  have eq (i : ι) (k : ι → ℤ) : V i (lattice h k) = W i (lattice h k) := by
    by_cases hx : lattice h k ∈ Ω
    · have t' : U i (lattice h k) - V i (lattice h k) =
          U i (lattice h k) - W i (lattice h k) := (readout_eq g).mp a i k hx
      linarith only [t']
    exact (z i k hx).symm.trans (y i k hx)
  exact ⟨eq,funext (fun i => RK_same h (eq i))⟩

theorem solve_lift (m : Mesh h Hmax) (le : Hmax ≤ H₀) (hp : 0 ≤ H₀)
    (hr : 0 ≤ R) (bounded : ∀ x ∈ Ω, ‖x‖ ≤ R)
    (q : SymmetricBonds ν δ) (hd : 0 ≤ δ)
    (ha : 0 < α) (hb : 0 ≤ β) (r : Rows ν h U) (F : Displacement ι) :
    ∃ V, Solved ν h Ω α β U F V := by
  obtain ⟨A,z,p⟩ := solve_zero m le hp hr bounded q hd ha hb
    (-F - projectedOp ν h α β U)
  refine ⟨U-A,prescribed_unique m le hp hr bounded q hd ha hb r ?_ ?_⟩
  · intro i k hx
    rw [Pi.sub_apply,Pi.sub_apply,z i k hx,sub_zero]
  intro i k hx
  have t := p i k hx
  simp only [Pi.sub_apply,Pi.neg_apply] at t
  rw [projected_subtract m r (array_rows m q.toMoment bounded z),Pi.sub_apply,Pi.sub_apply]
  linarith only [t]

#print axioms solve_lift

end NonLocalLib.Application.S12.Interpolation
