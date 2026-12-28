module

public import NonLocalLib.Application.I6FifthForm
public import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# A physical Green identity on the horizontal mesh
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.I6.Graded.Fifth
open MeasureTheory Filter Topology Set Metric
open scoped ENNReal NNReal RealInnerProductSpace
open H7Continue Reference
variable {d N : ℕ} {h C A ρ : ℝ}
    {ι σ : Type*} [Fintype ι] [DecidableEq ι]
    {T : Board d h C N ι σ}

def slope (u : Field d) (e x : Plane d) := ⟪u.grad x,e⟫

def curvature (u : Field d) (e x : Plane d) := ⟪e,u.Hess x e⟫

theorem slope_cont (u : Field d) (e : Plane d) : Continuous (slope u e) :=
  u.cgrad.inner continuous_const

theorem curvature_cont (u : Field d) (e : Plane d) : Continuous (curvature u e) :=
  continuous_const.inner (u.smooth.clm_apply continuous_const)

theorem first_dir (u : Field d) (e x : Plane d) :
    fderiv ℝ u.u x e = slope u e x := by
  rw [(u.first x).fderiv]
  rfl

theorem second_dir (u : Field d) (e x : Plane d) :
    HasFDerivAt (slope u e) ((innerSL ℝ e).comp (u.Hess x)) x := by
  have he : slope u e = (innerSL ℝ e) ∘ u.grad := by
    ext y
    exact real_inner_comm _ _
  rw [he]
  exact (innerSL ℝ e).hasFDerivAt.comp x (u.second x)

theorem dir_green (u v : Field d) (ht : tsupport u.u ⊆ interior (body T)) (e : Plane d) :
    (∫ x in body T, u.u x * curvature v e x) =
      -∫ x in body T, slope u e x * slope v e x := by
  have hc : HasCompactSupport u.u :=
    (compact_body T).of_isClosed_subset (isClosed_tsupport _) (ht.trans interior_subset)
  have hs : HasCompactSupport (slope u e) := by
    rw [show slope u e = fun x => fderiv ℝ u.u x e by funext x; exact (first_dir u e x).symm]
    exact (hc.fderiv ℝ).comp_left (g:=fun L : Plane d →L[ℝ] ℝ => L e) rfl
  have hs₁ (x : Plane d) : fderiv ℝ (slope v e) x e = curvature v e x := by
    rw [(second_dir v e x).fderiv]
    rfl
  have outside (x : Plane d) (hx : x ∉ body T) : x ∉ tsupport u.u :=
    fun h => hx (interior_subset (ht h))
  have hz (x : Plane d) (hx : x ∉ body T) : u.u x * curvature v e x = 0 := by
    rw [image_eq_zero_of_notMem_tsupport (outside x hx),zero_mul]
  have hz' (x : Plane d) (hx : x ∉ body T) : slope u e x * slope v e x = 0 := by
    rw [← first_dir,fderiv_of_notMem_tsupport ℝ (outside x hx)]
    simp
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero hz,
    setIntegral_eq_integral_of_forall_compl_eq_zero hz']
  have hi := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (μ:=volume)
    (f:=u.u) (g:=slope v e) (v:=e)
    (by simp_rw [first_dir]
        exact ((slope_cont u e).mul (slope_cont v e)).integrable_of_hasCompactSupport hs.mul_right)
    (by simp_rw [hs₁]
        exact (u.cont.mul (curvature_cont v e)).integrable_of_hasCompactSupport hc.mul_right)
    ((u.cont.mul (slope_cont v e)).integrable_of_hasCompactSupport hc.mul_right)
    (fun x _ => (u.first x).differentiableAt) (fun x _ => (second_dir v e x).differentiableAt)
  simpa only [first_dir,hs₁] using hi

#print axioms dir_green

end NonLocalLib.Application.I6.Graded.Fifth
