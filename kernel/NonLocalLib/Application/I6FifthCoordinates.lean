module

public import NonLocalLib.Application.I6FifthMismatch
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# A realization of I6Graded coordinates in physical L² and H¹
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
variable [Fintype σ] {D : Form T B A}

namespace Hats
variable (L : Hats D)

theorem scale_error (P : Physical T A ρ) (hh : h ≤ A) (f : Field d)
    (a : σ → ℝ) (ha : ∀ j, T.boundary j → a j = 0) :
    h^2 * ‖smoothPair T f - D.pair (L.nodal a)‖^2 ≤
      costFactor A * ρ * ∑ i, (T.S i).error a f := by
  let X := ∑ i, (T.S i).error a f
  have hx : 0 ≤ X := Finset.sum_nonneg fun i _ => (T.K i).R.avg_nonneg (fun _ => sq_nonneg _)
  have hρ := P.positive
  have hA := zero_lt_one.trans_le P.factor
  obtain ⟨hv,hg⟩ := L.pair_error P a ha f
  let u := readField T f.cont - B.inc (L.nodal a)
  let v := readField T f.cgrad - D.grad (L.nodal a)
  rw [Prod.norm_def]
  change h^2*(max ‖u‖ ‖v‖)^2 ≤ costFactor A * ρ * X
  rcases le_total ‖v‖ ‖u‖ with hu|hw
  · rw [max_eq_left hu]
    apply (mul_le_mul (pow_le_pow_left₀ T.positive.le hh 2) hv (sq_nonneg _)
      (sq_nonneg _)).trans
    rw [← mul_assoc,← mul_assoc,← pow_succ]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (factor_bound P.factor).2.2 hρ.le) hx
  rw [max_eq_right hw]
  exact hg.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right ((show A ≤ 2*A by linarith).trans
      (factor_bound P.factor).1) hρ.le) hx)

def coordinates (P : Physical T A ρ) (hh : h ≤ A) :
    Coordinates T B L.trial (Cylinder.controlSpace (baseVol T) (piece T))
      (PairSpace T) (costFactor A) ρ where
  physical := P.positive
  factor := (show 0 ≤ 2*A from mul_nonneg zero_le_two
    (zero_le_one.trans P.factor)).trans (factor_bound P.factor).1
  incl := D.pair
  field := smoothPair T
  read f := readField T f.cont
  compare u v := (D.compare P.factor u v).trans
    (mul_le_mul_of_nonneg_right (factor_bound P.factor).1 (sq_nonneg _))
  nodal := L.nodal
  constants := step T
  conform a _ := L.conforming a
  cellwise := P.step_mem
  scale := L.scale_error P hh
  measure f a := by
    have he := P.step_error f a
    have hp : A ≤ costFactor A := (show A ≤ 2*A by linarith [P.factor]).trans
      (factor_bound P.factor).1
    exact he.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hp P.positive.le)
      (Finset.sum_nonneg (fun i _ => (T.K i).R.avg_nonneg (fun _ => sq_nonneg _))))
  dirichlet u _ hd := D.smooth_approx P u hd

#print axioms coordinates

end Hats

end NonLocalLib.Application.I6.Graded.Fifth
