module

public import NonLocalLib.Application.G7ConsistencyEvent
public import NonLocalLib.Application.G8DebiasConsistency
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# G8 · Coordinate expression of the Fréchet derivatives at the sample
-/

@[expose] public section
noncomputable section

namespace NonLocalLib.Application.G8.Debias

open MeasureTheory Filter Topology Metric Set
open scoped ENNReal NNReal RealInnerProductSpace Classical

open NonLocalLib.Application.G7Moments NonLocalLib.Application.G7Taylor
open NonLocalLib.Application.G7Radial

variable {d : ℕ} {x : Vec d} {v φ f γ : Vec d → ℝ} {h δ K : ℝ}
    {A L R T J U F D₁ : ℝ}

def gradAt (v : Vec d → ℝ) (x : Vec d) (i : Fin d) := D v x (e i)
def hessAt (v : Vec d → ℝ) (x : Vec d) (i j : Fin d) := H v x (e i) (e j)

theorem lin_grad (v : Vec d → ℝ) (x z : Vec d) : linear (gradAt v x) z = D v x z := by
  calc
    _ = D v x (∑ i, z i • e i) := by simp [linear,gradAt,map_sum,mul_comm]
    _ = _ := by rw [coord]

theorem quad_hess (v : Vec d → ℝ) (x z : Vec d) :
    NonLocalLib.Application.G7Tests.quad (hessAt v x) z = H v x z z := by
  have hv : H v x z z = ∑ i, z i * H v x (e i) z := by
    let L := ContinuousLinearMap.apply ℝ ℝ z
    have he := congrArg L (congrArg (H v x) (coord z))
    simp only [map_sum,map_smul,smul_eq_mul] at he
    exact he.symm
  rw [hv]
  refine Finset.sum_congr rfl fun i _ => ?_
  have he := congrArg (H v x (e i)) (coord z)
  simp only [map_sum,map_smul,smul_eq_mul] at he
  rw [← he,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  unfold hessAt
  ring

theorem unit (i : Fin d) : ‖e i‖ = 1 := by simp [e,EuclideanSpace.single]

theorem basis_bound (h1 : ‖D v x‖ ≤ T) (i : Fin d) : |gradAt v x i| ≤ T := by
  rw [gradAt,← Real.norm_eq_abs]
  simpa [unit] using ((D v x).le_opNorm (e i)).trans (mul_le_mul_of_nonneg_right h1 (norm_nonneg _))

theorem hess_bound (h2 : ‖H v x‖ ≤ J) (i j : Fin d) : |hessAt v x i j| ≤ J := by
  have he := (H v x).le_opNorm (e i)
  have hh := (H v x (e i)).le_opNorm (e j)
  simp only [unit,mul_one] at he hh
  rw [hessAt,← Real.norm_eq_abs]
  exact hh.trans (he.trans h2)

theorem displace (hh : 0 < h) {y : Vec d} (hy : dist y x < 2*h) :
    ‖delta h x y‖ < 2 ∧ x + h • delta h x y = y := by
  rw [norm_delta hh,div_lt_iff₀ hh,delta,smul_inv_smul₀ hh.ne',add_sub_cancel]
  exact ⟨hy,rfl⟩

end NonLocalLib.Application.G8.Debias
