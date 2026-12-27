module

public import NonLocalLib.Application.I6GradedMeanProof
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# First-order elliptic approximation on the horizontal space
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.I6.Graded
open MeasureTheory Filter Topology Set Metric
open scoped ENNReal NNReal RealInnerProductSpace

open H7Continue Reference
variable {d N M : ℕ} {h C A ρ s Y γ : ℝ}
    {ι σ : Type*} [Fintype ι] [DecidableEq ι]
    {H F E Z : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [NormedAddCommGroup Z]
    {B : Base H F} {U : Submodule ℝ F} {W : Submodule ℝ H}
    {T : Board d h C N ι σ}

namespace Coordinates
variable (P : Coordinates T B U W Z A ρ)


variable [U.HasOrthogonalProjection]

theorem lift_sq {u : F} {f : Field d} {Q δ : ℝ} (hd : 0 < δ)
    (hu : ‖P.incl u - P.field f‖^2 ≤ δ)
    (hf : ρ * T.mass f ≤ Q + δ) (he : T.edgeSize f δ) :
    h^2 * ‖u - U.starProjection u‖^2 ≤
      2*A^2*h^4*Board.shapeFactor d C N*Q +
        (2*A*(h^2 + A*h^4*(4*C^4*Fintype.card ι*ρ + Board.shapeFactor d C N)))*δ := by
  have ha := P.factor
  have hr := P.physical
  have hp := Board.shape_nonneg d T.bound N
  let a := T.nodes f
  have haa : ∀ j, T.boundary j → a j = 0 := fun _ hj => T.homogeneous f hj
  have hb := P.scale f a haa
  have hc := T.global_error hd.le he
  have hi : h^2 * ‖P.field f - P.incl (P.nodal a)‖^2 ≤
      A*h^4*(4*C^4*Fintype.card ι*ρ*δ + Board.shapeFactor d C N*(Q+δ)) := by
    apply (hb.trans (mul_le_mul_of_nonneg_left hc (by positivity))).trans
    apply le_trans _ (mul_le_mul_of_nonneg_left
      (add_le_add_right (mul_le_mul_of_nonneg_left hf hp) _) (by positivity))
    exact le_of_eq (by ring)
  apply (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _)
    (Base.residual_le u (P.conform a haa)) 2) (sq_nonneg h)).trans
  apply (mul_le_mul_of_nonneg_left ((P.compare u (P.nodal a)).trans
    (mul_le_mul_of_nonneg_left (aux_sq (v:=P.field f)) ha)) (sq_nonneg h)).trans
  have hsum := mul_le_mul_of_nonneg_left
    (add_le_add (mul_le_mul_of_nonneg_left hu (sq_nonneg h)) hi) (by positivity : 0 ≤ 2*A)
  linarith only [hsum]

variable [CompleteSpace F] [CompleteSpace H]

theorem linear_sq (reg : P.Regular) (x : H) :
    ‖B.inc.adjoint x - U.starProjection (B.inc.adjoint x)‖^2 ≤
      2*A^3*Board.shapeFactor d C N*h^2*‖x‖^2 := by
  apply le_of_mul_le_mul_left _ (sq_pos_of_pos T.positive)
  apply remove_eps (c:=2*A*(h^2 + A*h^4*(4*C^4*Fintype.card ι*ρ + Board.shapeFactor d C N)))
  intro δ hd
  obtain ⟨f,hu,hf,he⟩ := reg x δ hd
  exact (P.lift_sq hd hu hf he).trans_eq (by ring)

theorem ritz (reg : P.Regular) : B.Ritz U (linearSize A C d N * h) := by
  have ha := P.factor
  have hp := Board.shape_nonneg d T.bound N
  have hn : 0 ≤ linearSize A C d N * h := mul_nonneg (Real.sqrt_nonneg _) T.positive.le
  refine ⟨hn,fun x => ⟨_,U.starProjection_apply_mem (B.inc.adjoint x),?_⟩⟩
  apply le_of_sq_le_sq _ (mul_nonneg hn (norm_nonneg _))
  rw [mul_pow,mul_pow,linearSize,Real.sq_sqrt (by positivity)]
  exact P.linear_sq reg x

#print axioms ritz

end Coordinates

end NonLocalLib.Application.I6.Graded
