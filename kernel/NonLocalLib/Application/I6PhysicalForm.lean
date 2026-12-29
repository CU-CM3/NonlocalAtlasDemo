module
public import NonLocalLib.Application.I6FifthInjection
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# I6 · polarization of the symmetric diffusion and potential in (1.5)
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

/-- The symmetry stipulated in (1.5) is used explicitly. -/
def Symmetric : Prop :=
  ∀ᵐ x ∂baseVol T, ∀ v w : Plane d, ⟪v,D.diffusion x w⟫ = ⟪w,D.diffusion x v⟫

def mixedDensity (u w : F) (x : Plane d) : ℝ :=
  ⟪D.grad w x,D.diffusion x (D.grad u x)⟫ +
    D.reaction x * B.inc u x * B.inc w x

theorem mixed_rep (hsym : D.Symmetric) (u w : F) :
    D.mixedDensity u w =ᵐ[baseVol T] fun x =>
      (D.integrand (u+w) x - D.integrand u x - D.integrand w x) / 2 := by
  filter_upwards [hsym,Lp.coeFn_add (D.grad u) (D.grad w),Lp.coeFn_add (B.inc u) (B.inc w)]
    with x hs hg hb
  unfold mixedDensity integrand
  rw [map_add,map_add,hg,hb,Pi.add_apply,Pi.add_apply,map_add,inner_add_left,
    inner_add_right,inner_add_right,hs (D.grad u x) (D.grad w x)]
  ring

theorem mixed_int (ha : 1 ≤ A) (hsym : D.Symmetric) (u w : F) :
    Integrable (D.mixedDensity u w) (baseVol T) :=
  ((((D.integrable ha (u+w)).sub (D.integrable ha u)).sub
    (D.integrable ha w)).div_const 2).congr (D.mixed_rep hsym u w).symm

theorem mixed_eq (ha : 1 ≤ A) (hsym : D.Symmetric) (u w : F) :
    (∫ x, D.mixedDensity u w x ∂baseVol T) = ⟪u,w⟫ := by
  have h (z : F) : (∫ x, D.integrand z x ∂baseVol T) = ‖z‖^2 := (D.energy z).symm
  rw [integral_congr_ae (D.mixed_rep hsym u w),integral_div,
    integral_sub (show Integrable (fun x => D.integrand (u+w) x - D.integrand u x) (baseVol T)
      from (D.integrable ha (u+w)).sub (D.integrable ha u)) (D.integrable ha w),
    integral_sub (D.integrable ha (u+w)) (D.integrable ha u),h,h,h,norm_add_sq_real]
  ring

#print axioms mixed_rep
#print axioms mixed_int
#print axioms mixed_eq

end NonLocalLib.Application.I6.Graded.Fifth.Form
