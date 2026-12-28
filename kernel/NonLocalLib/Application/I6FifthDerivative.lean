module

public import NonLocalLib.Application.I6FifthSobolev
public import NonLocalLib.Application.I6FifthLaplacian
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The weak first derivative on the completed H¹ graph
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

theorem compact_parts (f g : Field d) (ht : tsupport g.u ⊆ interior (body T)) (e : Plane d) :
    (∫ x in body T, slope f e x * g.u x) =
      -∫ x in body T, f.u x * slope g e x := by
  have hc : HasCompactSupport g.u :=
    (compact_body T).of_isClosed_subset (isClosed_tsupport _) (ht.trans interior_subset)
  have hs : HasCompactSupport (slope g e) := by
    rw [show slope g e = fun x => fderiv ℝ g.u x e by funext x; exact (first_dir g e x).symm]
    exact (hc.fderiv ℝ).comp_left (g:=fun L : Plane d →L[ℝ] ℝ => L e) rfl
  have outside (x : Plane d) (hx : x ∉ body T) : x ∉ tsupport g.u :=
    fun h => hx (interior_subset (ht h))
  have hz (x : Plane d) (hx : x ∉ body T) : slope f e x * g.u x = 0 := by
    rw [image_eq_zero_of_notMem_tsupport (outside x hx),mul_zero]
  have hz' (x : Plane d) (hx : x ∉ body T) : f.u x * slope g e x = 0 := by
    rw [← first_dir,fderiv_of_notMem_tsupport ℝ (outside x hx)]
    simp
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero hz,
    setIntegral_eq_integral_of_forall_compl_eq_zero hz']
  have hi := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (μ:=volume)
    (f:=f.u) (g:=g.u) (v:=e)
    (by simp_rw [first_dir]
        exact ((slope_cont f e).mul g.cont).integrable_of_hasCompactSupport hc.mul_left)
    (by simp_rw [first_dir]
        exact (f.cont.mul (slope_cont g e)).integrable_of_hasCompactSupport hs.mul_left)
    ((f.cont.mul g.cont).integrable_of_hasCompactSupport hc.mul_left)
    (fun x _ => (f.first x).differentiableAt) (fun x _ => (g.first x).differentiableAt)
  simp_rw [first_dir] at hi
  rw [hi,neg_neg]

def component (T : Board d h C N ι σ) (e : Plane d) : HOne T →L[ℝ] Lp ℝ 2 (baseVol T) :=
  ((innerSL ℝ e).compLpL 2 (baseVol T)).comp (gradients T)

theorem component_ae (e : Plane d) (w : HOne T) :
    ∀ᵐ x ∂baseVol T, component T e w x = ⟪e,gradients T w x⟫ :=
  (innerSL ℝ e).coeFn_compLpL _

theorem component_join (T : Board d h C N ι σ) (e : Plane d) (f : Field d) :
    component T e (joined T f) = readField T (slope_cont f e) := by
  apply Lp.ext
  filter_upwards [component_ae e (joined T f),read_ae T (slope_cont f e),read_ae T f.cgrad]
    with x hx hy hz
  rw [hx,hy]
  change ⟪e,readField T f.cgrad x⟫ = _
  rw [hz,real_inner_comm]
  rfl

theorem first_weak (g : Field d) (ht : tsupport g.u ⊆ interior (body T))
    (e : Plane d) (w : HOne T) :
    ⟪component T e w,readField T g.cont⟫ =
      -⟪values T w,readField T (slope_cont g e)⟫ := by
  have hc : IsClosed {u : HOne T | ⟪component T e u,readField T g.cont⟫ =
      -⟪values T u,readField T (slope_cont g e)⟫} :=
    isClosed_eq ((component T e).continuous.inner continuous_const)
      ((values T).continuous.inner continuous_const).neg
  refine closure_minimal ?_ hc ((joined_dense T) w)
  rintro _ ⟨f,rfl⟩
  change ⟪component T e (joined T f),readField T g.cont⟫ =
      -⟪values T (joined T f),readField T (slope_cont g e)⟫
  rw [component_join]
  change ⟪readField T (slope_cont f e),readField T g.cont⟫ =
    -⟪readField T f.cont,readField T (slope_cont g e)⟫
  rw [inner_read,inner_read]
  simpa only [Real.inner_apply,mul_comm] using compact_parts f g ht e

#print axioms first_weak

end NonLocalLib.Application.I6.Graded.Fifth
