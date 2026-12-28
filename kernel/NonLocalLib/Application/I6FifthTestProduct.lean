module

public import NonLocalLib.Application.I6FifthPairing
public import NonLocalLib.Application.I6FifthShiftedBox
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Product tests for the weak Dirichlet Laplacian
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

theorem read_bound {Z : Type*} [NormedAddCommGroup Z] [InnerProductSpace ℝ Z]
    {g : Plane d → Z} (hg : Continuous g) (w : Field d) {K : ℝ}
    (hk : 0 ≤ K) (h : ∀ᵐ x ∂baseVol T, ‖g x‖ ≤ K * ‖w.u x‖) :
    ‖readField T hg‖ ≤ K * ‖readField T w.cont‖ := by
  apply le_of_sq_le_sq _ (mul_nonneg hk (norm_nonneg _))
  rw [mul_pow,norm_sq_int,norm_sq_int,← integral_const_mul]
  apply integral_mono_ae (l2_sq _) ((l2_sq _).const_mul _)
  filter_upwards [h,read_ae T hg,read_ae T w.cont] with x hx hz hw
  rw [hz,hw,← mul_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) hx _

namespace Form
variable (D : Form T B A)
    {v : F} {g : Lp ℝ 2 (baseVol T)}

theorem poisson_product (hf : D.poisson g v) (w : Field d)
    (hw : tsupport w.u ⊆ interior (body T)) (p : Field d) :
    pairing p.u (D.grad v) (readField T w.cgrad) =
      ⟪g,readField T (product w p).cont⟫ -
      ⟪D.grad v,readField T (w.cont.smul p.cgrad)⟫ := by
  have h₀ : smoothPair T (product w p) ∈ zeroSpace T :=
    subset_closure ⟨product w p,(product_support w p).trans hw,rfl⟩
  obtain ⟨u,_,hu,hu'⟩ := D.smooth_strong (product w p) h₀
  have he := hf u
  rw [hu,hu'] at he
  have h₁ : readField T (product w p).cgrad =
      readField T (w.cont.smul p.cgrad) + readField T (p.cont.smul w.cgrad) :=
    read_add T _ _
  rw [he,h₁,inner_add_right,add_sub_cancel_left,L2.inner_def]
  apply integral_congr_ae
  filter_upwards [read_ae T (p.cont.smul w.cgrad),read_ae T w.cgrad] with x hx hy
  rw [hx,hy]
  exact (real_inner_smul_right _ _ _).symm

#print axioms poisson_product

end Form

end NonLocalLib.Application.I6.Graded.Fifth
