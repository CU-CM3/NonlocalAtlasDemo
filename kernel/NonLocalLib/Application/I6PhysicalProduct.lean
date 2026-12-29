module
public import NonLocalLib.Application.I6PhysicalForm
public import NonLocalLib.Application.I6PhysicalFields
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# I6 · the entire bilinear form on the truncated cylinder
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.I6.Graded.Fifth.Form
open scoped RealInnerProductSpace
open MeasureTheory Filter Set Topology
open scoped ENNReal NNReal
open NonLocalLib.Kernel.Energy NonLocalLib.Kernel.Extension
open H7Continue Reference
variable {d N M : ℕ} {h C A ρ s Y γ K L R : ℝ}
  {ι σ : Type*} [Fintype ι] [DecidableEq ι] {T : Board d h C N ι σ}
  {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  {B : Base (Lp ℝ 2 (baseVol T)) F}

variable (D : Form T B A)
open Cylinder
local notation "H₀" => Lp ℝ 2 (baseVol T)
local notation "Z₀" => Space F (Lp ℝ 2 (baseVol T)) Y

def sectionForm (u w : F) (v q : H₀) : ℝ :=
  ∫ x, D.mixedDensity u w x + v x * q x ∂baseVol T

theorem sectionForm_int (ha : 1 ≤ A) (hsym : D.Symmetric) (u w : F) (v q : H₀) :
    Integrable (fun x => D.mixedDensity u w x + v x * q x) (baseVol T) :=
  (D.mixed_int ha hsym u w).add ((Lp.memLp v).integrable_mul (Lp.memLp q))

theorem sectionForm_eq (ha : 1 ≤ A) (hsym : D.Symmetric) (u w : F) (v q : H₀) :
    D.sectionForm u w v q = ⟪u,w⟫ + ⟪v,q⟫ := by
  have hi : Integrable (fun x => v x * q x) (baseVol T) :=
    (Lp.memLp v).integrable_mul (Lp.memLp q)
  rw [sectionForm,integral_add (D.mixed_int ha hsym u w) hi,D.mixed_eq ha hsym,L2.inner_def]
  congr 1
  apply integral_congr_ae
  filter_upwards with x
  rw [Real.inner_apply,mul_comm]

/-- Slice the cylinder integral in the extended coordinate. The base integral
involves the full matrix, the potential and both vertical derivatives. -/
def layer (s : ℝ) (z w : Z₀) (y : ℝ) : ℝ :=
  y^(1-2*s) / constant s * D.sectionForm (slice s z y) (slice s w y)
    (velocity s z y) (velocity s w y)

theorem layer_eq (ha : 1 ≤ A) (hsym : D.Symmetric) (S : Scale s Y) (z w : Z₀) :
    D.layer s z w =ᵐ[measure Y] fun y => ⟪z y,w y⟫ := by
  filter_upwards [reweight S z,reweight S w,ae_restrict_mem measurableSet_Ioc] with y hz hw hy
  rw [layer,D.sectionForm_eq ha hsym,← factor_sq S.order hy.1.le,hz,hw,weighted,weighted,
    real_inner_smul_left,real_inner_smul_right,← mul_assoc,← sq,WithLp.prod_inner_apply]

theorem layer_int (ha : 1 ≤ A) (hsym : D.Symmetric) (S : Scale s Y) (z w : Z₀) :
    Integrable (D.layer s z w) (measure Y) :=
  (L2.integrable_inner (𝕜 := ℝ) z w).congr (D.layer_eq ha hsym S z w).symm

theorem cylinder_form (ha : 1 ≤ A) (hsym : D.Symmetric) (S : Scale s Y) (z w : Z₀) :
    (∫ y in (0:ℝ)..Y, D.layer s z w y) = ⟪z,w⟫ := by
  rw [intervalIntegral.integral_of_le S.height.le,L2.inner_def]
  exact integral_congr_ae (D.layer_eq ha hsym S z w)

#print axioms sectionForm_int
#print axioms sectionForm_eq
#print axioms layer_eq
#print axioms layer_int
#print axioms cylinder_form

end NonLocalLib.Application.I6.Graded.Fifth.Form
