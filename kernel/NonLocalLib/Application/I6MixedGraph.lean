module
public import NonLocalLib.Application.I6DomainCriterion
public import NonLocalLib.Application.I6FifthUnique
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# I6 · Recovering the weak mixed derivatives in the closed second-order graph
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
variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    {B : Base (Lp ℝ 2 (baseVol T)) F}

def rowFunctional (a b : Plane d) : (Plane d →L[ℝ] Plane d) →L[ℝ] ℝ :=
  (innerSL ℝ b).comp (ContinuousLinearMap.apply ℝ (Plane d) a)

def rowEntry (T : Board d h C N ι σ) (a b : Plane d) :
    MatrixSpace T →L[ℝ] Lp ℝ 2 (baseVol T) := (rowFunctional a b).compLpL 2 (baseVol T)

def slopeEntry (T : Board d h C N ι σ) (b : Plane d) :
    Lp (Plane d) 2 (baseVol T) →L[ℝ] Lp ℝ 2 (baseVol T) :=
  (innerSL ℝ b).compLpL 2 (baseVol T)

theorem mixed_parts (u v : Field d) (ht : tsupport u.u ⊆ interior (body T)) (a b : Plane d) :
    (∫ x in body T, u.u x * ⟪b,v.Hess x a⟫) =
      -∫ x in body T, slope u a x * slope v b x := by
  have hc : HasCompactSupport u.u :=
    (compact_body T).of_isClosed_subset (isClosed_tsupport _) (ht.trans interior_subset)
  have hs : HasCompactSupport (slope u a) := by
    rw [show slope u a = fun x => fderiv ℝ u.u x a by funext x; exact (first_dir u a x).symm]
    exact (hc.fderiv ℝ).comp_left (g:=fun L : Plane d →L[ℝ] ℝ => L a) rfl
  have hs₁ (x : Plane d) : fderiv ℝ (slope v b) x a = ⟪b,v.Hess x a⟫ := by
    rw [(second_dir v b x).fderiv]
    rfl
  have outside (x : Plane d) (hx : x ∉ body T) : x ∉ tsupport u.u :=
    fun h => hx (interior_subset (ht h))
  have hz (x : Plane d) (hx : x ∉ body T) : u.u x * ⟪b,v.Hess x a⟫ = 0 := by
    rw [image_eq_zero_of_notMem_tsupport (outside x hx),zero_mul]
  have hz' (x : Plane d) (hx : x ∉ body T) : slope u a x * slope v b x = 0 := by
    rw [← first_dir,fderiv_of_notMem_tsupport ℝ (outside x hx)]
    simp
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero hz,
    setIntegral_eq_integral_of_forall_compl_eq_zero hz']
  have hm : Continuous (fun x => ⟪b,v.Hess x a⟫) :=
    continuous_const.inner (v.smooth.clm_apply continuous_const)
  have hi := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (μ:=volume)
    (f:=u.u) (g:=slope v b) (v:=a)
    (by simp_rw [first_dir]
        exact ((slope_cont u a).mul (slope_cont v b)).integrable_of_hasCompactSupport hs.mul_right)
    (by simp_rw [hs₁]
        exact (u.cont.mul hm).integrable_of_hasCompactSupport hc.mul_right)
    ((u.cont.mul (slope_cont v b)).integrable_of_hasCompactSupport hc.mul_right)
    (fun x _ => (u.first x).differentiableAt) (fun x _ => (second_dir v b x).differentiableAt)
  simpa only [first_dir,hs₁] using hi

theorem row_ae (T : Board d h C N ι σ) (a b : Plane d) (q : MatrixSpace T) :
    ∀ᵐ x ∂baseVol T, rowEntry T a b q x = ⟪b,q x a⟫ :=
  (rowFunctional a b).coeFn_compLpL _

theorem slope_ae (T : Board d h C N ι σ) (b : Plane d) (z : Lp (Plane d) 2 (baseVol T)) :
    ∀ᵐ x ∂baseVol T, slopeEntry T b z x = ⟪b,z x⟫ :=
  (innerSL ℝ b).coeFn_compLpL _

#print axioms mixed_parts
#print axioms row_ae
#print axioms slope_ae

end NonLocalLib.Application.I6.Graded.Fifth
