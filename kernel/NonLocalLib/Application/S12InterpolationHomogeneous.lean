module

public import NonLocalLib.Application.S12InterpolationArray
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# S12 · The homogeneous finite problem has trivial nodal kernel

The coefficient estimate is used directly. The conclusion
is equality on all grid samples and hence equality of the
trial reconstructions, without any assumption on arbitrary
off-grid values of the coefficient representatives.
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

omit [DecidableEq ι] in
theorem readout_zero_product (e : readout h S V = 0) (U : Displacement ι) :
    siteProduct h S U V = 0 := by
  apply Finset.sum_eq_zero
  intro k _
  apply Finset.sum_eq_zero
  intro i _
  have g : V i (lattice h k) = 0 := congrFun (congrFun e k) i
  rw [g,mul_zero]

omit [DecidableEq ι] in
theorem zero_readout (e : siteSquare h S U ≤ 0) : readout h S U = 0 := by
  funext k i
  have b : (U i (lattice h k))^2 ≤ ∑ j, (U j (lattice h k))^2 :=
    Finset.single_le_sum (f := fun j => (U j (lattice h k))^2)
      (fun _ _ => sq_nonneg _) (Finset.mem_univ i)
  have d : (∑ j, (U j (lattice h k))^2) ≤ siteSquare h S U :=
    Finset.single_le_sum (f := fun p : S => ∑ j, (U j (lattice h p))^2)
      (fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _) (Finset.mem_univ k)
  have p := (b.trans d).trans e
  change U i (lattice h k) = 0
  nlinarith

theorem homogeneous_zero (m : Mesh h Hmax) (le : Hmax ≤ H₀) (hp : 0 ≤ H₀)
    (hr : 0 ≤ R) (bounded : ∀ x ∈ Ω, ‖x‖ ≤ R)
    (q : SymmetricBonds ν δ) (hd : 0 ≤ δ)
    (a : SiteSet h Ω S) (z : InteriorArray h Ω U) (ha : 0 < α) (hb : 0 ≤ β)
    (e : readout h S (-projectedOp ν h α β U) = 0) :
    readout h S U = 0 := by
  have p := site_coercive m le hp hr bounded q hd le_rfl a z ha.le hb
  rw [readout_zero_product e,mul_zero] at p
  apply zero_readout
  exact nonpos_of_mul_nonpos_right p (diagonalFloor_pos _ ha)

theorem trial_unique (m : Mesh h Hmax) (le : Hmax ≤ H₀) (hp : 0 ≤ H₀)
    (hr : 0 ≤ R) (bounded : ∀ x ∈ Ω, ‖x‖ ≤ R)
    (q : SymmetricBonds ν δ) (hd : 0 ≤ δ) (a : SiteSet h Ω S)
    (zu : InteriorArray h Ω U) (zv : InteriorArray h Ω V) (ha : 0 < α) (hb : 0 ≤ β)
    (e : readout h S (-projectedOp ν h α β U) =
      readout h S (-projectedOp ν h α β V)) :
    readout h S U = readout h S V := by
  have z : InteriorArray h Ω (U-V) := fun i k hx => by
    simp only [Pi.sub_apply,zu i k hx,zv i k hx,sub_zero]
  have g := projected_subtract m (array_rows m q.toMoment bounded zu)
    (array_rows m q.toMoment bounded zv) α β
  have eq : readout h S (-projectedOp ν h α β (U-V)) = 0 := by
    rw [g,neg_sub]
    funext k i
    have r : -projectedOp ν h α β U i (lattice h k) = -projectedOp ν h α β V i (lattice h k) :=
      congrFun (congrFun e k) i
    exact sub_eq_zero.mpr (neg_injective r.symm)
  exact sub_eq_zero.mp (homogeneous_zero m le hp hr bounded q hd a z ha hb eq)

#print axioms trial_unique

end NonLocalLib.Application.S12.Interpolation
