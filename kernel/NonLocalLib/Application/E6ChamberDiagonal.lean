module

public import NonLocalLib.Application.E6ChamberPolar
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Dissipativity of the Dirichlet multiplier and its finite graph sections
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.E6Cylinder.Trajectories
open MeasureTheory Filter Topology Set Metric
open Real
open scoped ENNReal NNReal Classical BigOperators

open scoped RealInnerProductSpace
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  {e : HilbertBasis ℕ ℝ H} {a b : ℕ → ℝ} {x y u v : H}

def Graph (e : HilbertBasis ℕ ℝ H) (a : ℕ → ℝ) (x y : H) : Prop :=
  ∀ k, ⟪e k,x⟫ = -(a k) * ⟪e k,y⟫

theorem Graph.dissipative (h : Graph e a x y) (g : Graph e a u v)
    (ha : ∀ k, 0 ≤ a k) : ⟪x-u,y-v⟫ ≤ 0 := by
  apply HasSum.nonpos _ (e.hasSum_inner_mul_inner (x-u) (y-v))
  intro k
  rw [real_inner_comm (e k),inner_sub_right,inner_sub_right,h k,g k]
  convert mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (ha k))
    (sq_nonneg (⟪e k,y⟫ - ⟪e k,v⟫)) using 1
  ring

def modeSum (e : HilbertBasis ℕ ℝ H) (s : Finset ℕ) (c : ℕ → ℝ) : H :=
  ∑ k ∈ s, c k • e k

theorem piece_coord (s : Finset ℕ) (c : ℕ → ℝ) (i : ℕ) :
    ⟪e i,modeSum e s c⟫ = if i ∈ s then c i else 0 := by
  rw [modeSum,inner_sum]
  simp only [real_inner_smul_right,orthonormal_iff_ite.mp e.orthonormal,
    mul_ite,mul_one,mul_zero,Finset.sum_ite_eq]

theorem graph_piece (s : Finset ℕ) (c : ℕ → ℝ) :
    Graph e a (modeSum e s (fun k => -a k * c k)) (modeSum e s c) := by
  intro i
  rw [piece_coord,piece_coord]
  split <;> simp

theorem reconstruct (e : HilbertBasis ℕ ℝ H) (x : H) :
    Tendsto (fun n => modeSum e (Finset.range n) fun k => ⟪e k,x⟫) atTop (𝓝 x) := by
  simpa only [modeSum,HilbertBasis.repr_apply_apply] using (e.hasSum_repr x).tendsto_sum_nat

end NonLocalLib.Application.E6Cylinder.Trajectories
