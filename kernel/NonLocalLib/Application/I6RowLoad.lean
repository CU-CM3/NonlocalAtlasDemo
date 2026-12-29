module
public import NonLocalLib.Application.I6GraphHessian
public import NonLocalLib.Application.I6FluxBound
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# I6 · A single mixed derivative as data for a vector flux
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

def directionalFlux (T : Board d h C N ι σ) (a b : Plane d) (z : Lp (Plane d) 2 (baseVol T)) :=
  ((innerSL ℝ b).smulRight a).compLpL 2 (baseVol T) z

theorem directional_ae (T : Board d h C N ι σ) (a b : Plane d) (z : Lp (Plane d) 2 (baseVol T)) :
    ∀ᵐ x ∂baseVol T, directionalFlux T a b z x = ⟪b,z x⟫ • a :=
  ((innerSL ℝ b).smulRight a).coeFn_compLpL _

theorem directional_pair (T : Board d h C N ι σ) (a b : Plane d) (z : Lp (Plane d) 2 (baseVol T))
    (f : Field d) :
    ⟪directionalFlux T a b z,readField T f.cgrad⟫ =
      ⟪slopeEntry T b z,readField T (slope_cont f a)⟫ := by
  rw [L2.inner_def,L2.inner_def]
  apply integral_congr_ae
  filter_upwards [directional_ae T a b z,slope_ae T b z,read_ae T f.cgrad,
    read_ae T (slope_cont f a)] with x hx hy hz ht
  rw [hx,hy,hz,ht,real_inner_smul_left,Real.inner_apply,real_inner_comm (f.grad x) a]
  rfl

namespace Form
variable (D : Form T B A)

/-- Each rank-one component of the gradient of an H² state has
distributional negative divergence given by a component of the Hessian. -/
theorem row_load {v : F} {q : MatrixSpace T} (hq : (D.pair v,q) ∈ secondGraph T)
    (a b : Plane d) :
    D.fluxLoad (directionalFlux T a b (D.grad v)) (-rowEntry T a b q) := by
  intro w
  have hw : D.pair w ∈ zeroSpace T := by rw [← D.domain]; exact ⟨w,rfl⟩
  have hc : IsClosed {u : PairSpace T | ⟪-rowEntry T a b q,u.1⟫ =
      ⟪directionalFlux T a b (D.grad v),u.2⟫} :=
    isClosed_eq (continuous_const.inner continuous_fst) (continuous_const.inner continuous_snd)
  refine closure_minimal ?_ hc hw
  rintro _ ⟨f,hf,rfl⟩
  change ⟪-rowEntry T a b q,readField T f.cont⟫ =
    ⟪directionalFlux T a b (D.grad v),readField T f.cgrad⟫
  rw [directional_pair,inner_neg_left,row_weak hq f hf,neg_neg]
  rfl

#print axioms directional_ae
#print axioms directional_pair
#print axioms row_load

end Form

end NonLocalLib.Application.I6.Graded.Fifth
