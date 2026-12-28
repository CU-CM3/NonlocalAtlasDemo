module

public import NonLocalLib.Kernel.SliceEnergy
public import NonLocalLib.Kernel.SliceOffset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.GCongr

/-! # Interior bonds and comparison with the full slice energy -/

@[expose] public section
noncomputable section
namespace NonLocalLib.Kernel.SliceLimit
open MeasureTheory Filter Topology Set Finset

open scoped ENNReal RealInnerProductSpace
variable {A B : ℝ}
variable (P : Grid A B)
variable {f : ℝ → ℝ} {a b ε M h : ℝ} {D : Set ℝ} {u v : ℝ → ℝ}

open scoped Classical
def bond (D : Set ℝ) (h : ℝ) (u : ℝ → ℝ) (x : ℝ) :=
  if x ∈ D ∧ x+h ∈ D then u (x+h)-u x else 0

def Grid.sumCost (f : ℝ → ℝ) (d : ℕ → ℝ) :=
  ∑ i ∈ Finset.range P.N, f ((d i)^2/P.h)

theorem bond_abs (hM : 0 ≤ M) (D : Set ℝ) (v : ℝ → ℝ) (x h : ℝ) :
    |bond D h (bounded D M v) x| ≤ 2*M := by
  unfold bond
  split
  · exact (abs_sub _ _).trans ((add_le_add (bounded_abs hM _ _ _)
      (bounded_abs hM _ _ _)).trans_eq (two_mul _).symm)
  rw [abs_zero]; positivity

theorem bond_le (H : Potential f a b) (hh : 0 < h) (D : Set ℝ) (v : ℝ → ℝ) (x M : ℝ) :
    f ((bond D h (bounded D M v) x)^2/h) ≤ h * D.indicator (rate f h v) x := by
  by_cases hx : x ∈ D
  · rw [indicator_of_mem hx,rate,mul_div_cancel₀ _ hh.ne']
    unfold bond
    split
    next h' =>
      simp only [bounded,indicator_of_mem hx,indicator_of_mem h'.2]
      apply H.mono (by exact div_nonneg (sq_nonneg _) hh.le) (by exact div_nonneg (sq_nonneg _) hh.le)
      apply div_le_div_of_nonneg_right _ hh.le
      simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (clip_dist M (v (x+h)) (v x)) 2
    · simpa [H.origin] using H.nonneg (show 0 ≤ (v (x+h)-v x)^2/h by positivity)
  · simp [bond,hx,H.origin]

theorem Grid.bonds (H : Potential f a b) (D : Set ℝ) (v : ℝ → ℝ) (M r : ℝ) :
    P.sumCost f (fun i => bond D P.h (SliceLimit.bounded D M v) (P.t i+r)) ≤
      P.h * ∑ i ∈ Finset.range P.N, D.indicator (rate f P.h v) (P.t i+r) := by
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum fun i _ => bond_le H P.pos D v _ M

theorem Grid.cost_pos (H : Potential f a b) (d : ℕ → ℝ) : 0 ≤ P.sumCost f d :=
  Finset.sum_nonneg fun _ _ => H.nonneg (div_nonneg (sq_nonneg _) P.pos.le)

#print axioms bond_abs
#print axioms bond_le
#print axioms Grid.bonds
#print axioms Grid.cost_pos
end NonLocalLib.Kernel.SliceLimit
