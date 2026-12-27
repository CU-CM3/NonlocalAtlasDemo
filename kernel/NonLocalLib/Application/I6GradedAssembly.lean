module

public import NonLocalLib.Application.I6GradedBoard
public import NonLocalLib.Application.I6GradedShapeError
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# A global estimate with a separately controlled boundary term
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.I6.Graded
open MeasureTheory Filter Topology Set Metric
open scoped ENNReal NNReal RealInnerProductSpace

open H7Continue
namespace Reference
variable {d : ℕ} {h C : ℝ}
    {Z : Type*} [NormedAddCommGroup Z] [InnerProductSpace ℝ Z] [CompleteSpace Z]

variable {ι σ : Type*} [Fintype ι] [DecidableEq ι] {N : ℕ}


namespace Board
variable (T : Board d h C N ι σ)


def totalError (f : Field d) := ∑ i, (T.S i).error (T.nodes f) f

def shapeFactor (d : ℕ) (C : ℝ) (N : ℕ) :=
  4*C^4*pathFactor d C N*C + 2*(Region.pc d ^ 2 + Region.pc d)

theorem shape_nonneg (d : ℕ) (hC : 0 ≤ C) (N : ℕ) : 0 ≤ shapeFactor d C N := by
  have := path_nn d C N
  have := Region.pc_pos d
  unfold shapeFactor
  positivity

theorem local_error (i : ι) {f : Field d} {ε : ℝ} (he : 0 ≤ ε) (hf : T.edgeSize f ε) :
    (T.S i).error (T.nodes f) f ≤
      h^4 * (4*C^4*ε + (4*C^4*pathFactor d C N)*starMass T.K (T.patch i) f +
        2*(Region.pc d ^ 2 + Region.pc d)*(T.K i).mass f) := by
  have := path_nn d C N
  have := star_nn T.K (T.patch i) f
  apply ((T.S i).error_bound f _ (fun _ hj => T.node_bound i hj he hf)).trans_eq
  · ring
  positivity

theorem global_error {f : Field d} {ε : ℝ} (he : 0 ≤ ε) (hf : T.edgeSize f ε) :
    T.totalError f ≤ h^4 * (4*C^4*Fintype.card ι*ε + shapeFactor d C N*T.mass f) := by
  apply (Finset.sum_le_sum (s:=Finset.univ) (fun i _ => T.local_error i he hf)).trans
  simp only [← Finset.mul_sum,Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
  have h₁ := T.star_sum f
  have h₂ : 0 ≤ 4*C^4*pathFactor d C N := by have := path_nn d C N; positivity
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  unfold shapeFactor mass at *
  linarith only [mul_le_mul_of_nonneg_left h₁ h₂]

def totalGrad (f : Field d) := ∑ i, (T.K i).gradMass f

def totalMean (a : ι → ℝ) (f : Field d) :=
  ∑ i, (T.K i).R.avg (fun x => ‖(T.K i).u f x - a i‖^2)

def means (f : Field d) (i : ι) := (T.K i).R.avg ((T.K i).u f)

theorem global_mean (f : Field d) :
    T.totalMean (T.means f) f ≤ Region.pc d * h^2 * T.totalGrad f := by
  rw [totalGrad,Finset.mul_sum]
  exact Finset.sum_le_sum fun i _ => (T.K i).mean_error f

#print axioms global_error
#print axioms global_mean

end Board

end Reference

end NonLocalLib.Application.I6.Graded
