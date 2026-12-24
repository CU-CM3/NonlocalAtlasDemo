module

public import NonLocalLib.Application.S12InterpolationHomogeneous
public import NonLocalLib.Application.S12InterpolationScalar
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# S12 · Existence of the actual discrete displacement

The finite operator is built by extending nodal arrays,
applying the two-projection collocation operator, then
sampling the negative of its value. Its trivial kernel
makes it surjective on the same finite array space.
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

def system (ν : Measure (ι → ℝ)) (h : ι → ℝ) (S : Finset (ι → ℤ))
    (α β : ℝ) (v : Values ι S) : Values ι S :=
  readout h S (-projectedOp ν h α β (extendValues h v))

theorem system_sub (m : Mesh h Hmax) (q : Moment ν)
    (bounded : ∀ x ∈ Ω, ‖x‖ ≤ R) (g : SiteSet h Ω S)
    (α β : ℝ) (v w : Values ι S) :
    system ν h S α β (v-w) = system ν h S α β v - system ν h S α β w := by
  have e := projected_subtract m (array_rows m q bounded (extend_interior g v))
    (array_rows m q bounded (extend_interior g w)) α β
  unfold system
  rw [extend_sub,e]
  funext k i
  simp only [readout,Pi.neg_apply,Pi.sub_apply]
  ring

def linearSystem (m : Mesh h Hmax) (q : Moment ν)
    (bounded : ∀ x ∈ Ω, ‖x‖ ≤ R) (g : SiteSet h Ω S)
    (α β : ℝ) : Values ι S →ₗ[ℝ] Values ι S where
  toFun := system ν h S α β
  map_add' v w := by
    apply sub_eq_iff_eq_add.mp
    rw [← system_sub m q bounded g,add_sub_cancel_right]
  map_smul' r v := by
    change system ν h S α β (r • v) = r • system ν h S α β v
    unfold system
    rw [extend_smul,projected_smul m]
    funext k i
    simp only [readout,Pi.neg_apply,Pi.smul_apply,smul_eq_mul]
    ring

theorem system_bijective (m : Mesh h Hmax) (le : Hmax ≤ H₀) (hp : 0 ≤ H₀)
    (hr : 0 ≤ R) (bounded : ∀ x ∈ Ω, ‖x‖ ≤ R)
    (q : SymmetricBonds ν δ) (hd : 0 ≤ δ)
    (g : SiteSet h Ω S) (ha : 0 < α) (hb : 0 ≤ β) :
    Bijective (system ν h S α β) := by
  have i : Injective (linearSystem m q.toMoment bounded g α β) := by
    intro v w e
    have p := trial_unique m le hp hr bounded q hd g
      (extend_interior g v) (extend_interior g w) ha hb e
    rwa [readout_extend m,readout_extend m] at p
  exact ⟨i,LinearMap.injective_iff_surjective.mp i⟩

theorem solve_zero (m : Mesh h Hmax) (le : Hmax ≤ H₀) (hp : 0 ≤ H₀)
    (hr : 0 ≤ R) (bounded : ∀ x ∈ Ω, ‖x‖ ≤ R)
    (q : SymmetricBonds ν δ) (hd : 0 ≤ δ)
    (ha : 0 < α) (hb : 0 ≤ β) (F : Displacement ι) :
    ∃ V, InteriorArray h Ω V ∧ Collocation ν h Ω α β V F := by
  obtain ⟨S,g⟩ := sites_exist m bounded
  obtain ⟨v,r⟩ := (system_bijective m le hp hr bounded q hd g ha hb).2 (readout h S F)
  exact ⟨extendValues h v,extend_interior g v,(readout_eq g).mp r⟩

#print axioms solve_zero

end NonLocalLib.Application.S12.Interpolation
