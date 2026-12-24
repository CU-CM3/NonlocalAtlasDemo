module

public import NonLocalLib.Application.S12InterpolationDisplacement
public import NonLocalLib.Application.S12InterpolationResidual
public import NonLocalLib.Application.S12InterpolationZeroData
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# S12 · Uniform stability-to-error transfer

The exterior coefficient condition is explicit. An interior
load discrepancy is allowed at the same order as the
consistency error. The inverse stability constant K is
supplied independently of the solution and its residual.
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

variable {α β L t : ℝ}

def transferConstant (ι : Type*) [Fintype ι] (R H₀ K M B L E : ℝ) :=
  2*(boxConstant ι R H₀*(C0 ι*M) + K*(boxConstant ι R H₀*(L*B+E)))

def ErrorBound (h : ι → ℝ) (Ω : Set (ι → ℝ)) (U V : Displacement ι) (A : ℝ) : Prop :=
  IntegrableOn (errorDensity h U V) Ω ∧ solutionError h Ω U V ≤ A

theorem transfer (m : Mesh h Hmax) (le : Hmax ≤ H₀) (hp : 0 ≤ H₀)
    (bounded : ∀ x ∈ Ω, ‖x‖ ≤ R) (ho : MeasurableSet Ω)
    (q : SymmetricBonds ν δ) (a : Angular ν)
    (d : ∀ j, Jet (U j) B) (hb : 0 ≤ B)
    (b : ∀ j, Order2 (U j) M) (hm : 0 ≤ M)
    (z : InteriorArray h Ω (U-V)) (stab : Stability ν h Ω α β K) (hk : 0 ≤ K)
    (sol : Collocation ν h Ω α β V F)
    (hl : 0 ≤ L) (he : 0 ≤ E) (ht : Hmax^2 ≤ t)
    (err : ∀ i x, |projectedOp ν h α β U i x - W i x| ≤ L*B*t)
    (load : ∀ i k, lattice h k ∈ Ω → |W i (lattice h k) + F i (lattice h k)| ≤ E*t) :
    ErrorBound h Ω U V (transferConstant ι R H₀ K M B L E * t) := by
  have ht' := (sq_nonneg Hmax).trans ht
  have e := coefficient_error m le hp bounded q a d hb z stab hk sol
    (by positivity : 0 ≤ L*B*t) (by positivity : 0 ≤ E*t) err load
  obtain ⟨fi,hf⟩ := displacement_control m le hp bounded ho z d b hm
  have hc := C0_nonneg ι
  have h₁ := mul_le_mul_of_nonneg_left ht (mul_nonneg hc hm)
  have h₂ := mul_le_mul_of_nonneg_left h₁ (box_nonneg ι R H₀)
  exact ⟨fi,hf.trans ((mul_le_mul_of_nonneg_left
    (add_le_add h₂ e) (by norm_num : (0:ℝ) ≤ 2)).trans_eq (by unfold transferConstant;ring))⟩

def ExteriorMatch (h : ι → ℝ) (Ω : Set (ι → ℝ)) (U V : Displacement ι) : Prop :=
  ∀ i k, lattice h k ∉ Ω → U i (lattice h k) = V i (lattice h k)

omit [DecidableEq ι] [Fintype ι] in
theorem ExteriorMatch.homogeneous (z : ExteriorMatch h Ω U V) :
    InteriorArray h Ω (U-V) := fun i k hx => sub_eq_zero.mpr (z i k hx)

omit [DecidableEq ι] [Fintype ι] in
theorem exterior_match (z : ExteriorZero Ω U) (v : InteriorArray h Ω V) :
    ExteriorMatch h Ω U V := fun i k e => (z i _ e).trans (v i k e).symm

#print axioms transfer

end NonLocalLib.Application.S12.Interpolation
