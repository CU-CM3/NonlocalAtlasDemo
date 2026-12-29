module
public import NonLocalLib.Application.I6FluxBound
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# I6 · Identifying the actual flux and its weak action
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
namespace Form.Gap

variable {D : Form T B A} (G : Gap D)

/-- The principal flux exists as an L² vector field. Its action on all
Dirichlet tests agrees with the form after subtracting the reaction. -/
theorem diffusion_flux (v : F) :
    ∃ z : Lp (Plane d) 2 (baseVol T),
      (∀ᵐ x ∂baseVol T, z x = (A-G.c x) • D.grad v x) ∧
      ∀ w : F, ⟪z,D.grad w⟫ = ⟪v,w⟫ - ⟪D.pot (B.inc v),B.inc w⟫ := by
  have hi : MemLp (fun x => G.c x • D.grad v x) 2 (baseVol T) := by
    apply (Lp.memLp (D.grad v)).of_le_mul (c := G.θ)
      (G.lip.continuous.aestronglyMeasurable.smul (Lp.aestronglyMeasurable _))
    filter_upwards [G.cap] with x hx
    change ‖G.c x • D.grad v x‖ ≤ _
    rw [norm_smul,Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right hx (norm_nonneg _)
  let p := hi.toLp _
  have he : ∀ᵐ x ∂baseVol T, p x = G.c x • D.grad v x := hi.coeFn_toLp
  refine ⟨A • D.grad v - p,?_,fun w => ?_⟩
  · filter_upwards [Lp.coeFn_sub (A • D.grad v) p,Lp.coeFn_smul A (D.grad v),he] with x hx hy hz
    rw [hx,Pi.sub_apply,hy,Pi.smul_apply,hz,sub_smul]
  have hr : ⟪p,D.grad w⟫ = pairing G.c (D.grad v) (D.grad w) := by
    rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [he] with x hx
    rw [hx,real_inner_smul_left]
  rw [inner_sub_left,real_inner_smul_left,hr]
  linarith only [G.compare v w]

#print axioms diffusion_flux

end Form.Gap

end NonLocalLib.Application.I6.Graded.Fifth
