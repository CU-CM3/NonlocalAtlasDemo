module
public import NonLocalLib.Application.I6DiffusionFlux
public import NonLocalLib.Application.I6Reciprocal
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# I6 · Equality of operator domains for Lipschitz scalar diffusion

Neither the geometry nor the strong regularity estimate enters these two directions.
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

variable {D : Form T B A} (G : Gap D) [CompleteSpace F]
variable {v : F} {g : Lp ℝ 2 (baseVol T)}

theorem to_operator (ha : 1 ≤ A) (hf : D.poisson g v) :
    ∃ f, B.inc.adjoint f = v ∧
      ‖f‖ ≤ ((A+G.θ)*‖g‖ + G.k*‖D.grad v‖) + A*‖B.inc v‖ := by
  obtain ⟨z,hz,hg⟩ := G.diffusion_flux v
  have hb : 0 ≤ A+G.θ := add_nonneg (zero_le_one.trans ha) G.nonneg
  obtain ⟨p,hp,hn⟩ := D.multiply_flux ha (z := D.grad v) (g := g)
    hf G.direct_lip hb (G.ends.mono fun _ h => h.2) hz
  refine ⟨p + D.pot (B.inc v),?_,(norm_add_le _ _).trans (add_le_add hn (potential D v ha))⟩
  apply ext_inner_right ℝ
  intro w
  rw [B.inc.adjoint_inner_left,inner_add_left,hp w,hg w,sub_add_cancel]

theorem to_laplace (ha : 1 ≤ A) (hf : B.inc.adjoint g = v) :
    ∃ f, D.poisson f v ∧ ‖f‖ ≤
      (G.floorVal:ℝ)⁻¹*(‖g‖ + A*‖B.inc v‖) +
      (G.k / (G.floorVal:ℝ)^2)*((A+G.θ)*‖D.grad v‖) := by
  obtain ⟨z,hz,hg⟩ := G.diffusion_flux v
  have hload : D.fluxLoad z (g-D.pot (B.inc v)) := by
    intro w
    rw [inner_sub_left,← B.inc.adjoint_inner_left,hf,hg]
  obtain ⟨b,hl,hb,hi⟩ := G.reciprocal
  have hm : ∀ᵐ x ∂baseVol T, D.grad v x = b x • z x := by
    filter_upwards [hz,hi] with x hx he
    rw [hx,smul_smul,he,one_smul]
  have hr := (inv_pos.mpr G.floor_pos).le
  obtain ⟨f,hf',hn⟩ := D.multiply_flux ha hload hl hr hb hm
  have hz' : ‖z‖ ≤ (A+G.θ)*‖D.grad v‖ := by
    apply le_of_sq_le_sq _ (mul_nonneg (add_nonneg (zero_le_one.trans ha) G.nonneg) (norm_nonneg _))
    rw [mul_pow,norm_sq_int,norm_sq_int,← integral_const_mul]
    apply integral_mono_ae (l2_sq _) ((l2_sq _).const_mul _)
    filter_upwards [hz,G.ends] with x hx hu
    rw [hx,norm_smul,mul_pow,Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) hu.2 _) (sq_nonneg _)
  rw [NNReal.coe_div,NNReal.coe_pow] at hn
  refine ⟨f,hf',hn.trans (add_le_add ?_ (mul_le_mul_of_nonneg_left hz' (by positivity)))⟩
  exact mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans
    (add_le_add le_rfl (potential D v ha))) hr

include G in
theorem same_domain (ha : 1 ≤ A) (u : F) :
    u ∈ Set.range B.inc.adjoint ↔ ∃ f, D.poisson f u := by
  constructor
  · rintro ⟨f,hf⟩
    obtain ⟨g,hg,_⟩ := G.to_laplace ha hf
    exact ⟨g,hg⟩
  rintro ⟨f,hf⟩
  obtain ⟨g,hg,_⟩ := G.to_operator ha hf
  exact ⟨g,hg⟩

#print axioms to_operator
#print axioms to_laplace
#print axioms same_domain

end Form.Gap

end NonLocalLib.Application.I6.Graded.Fifth
