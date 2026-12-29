module
public import NonLocalLib.Application.I6ChamberMatrix
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# I6 · Shifted comparison problems and the trace of the actual Hessian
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
namespace Form

open NonLocalLib.Kernel.Variational
variable (D : Form T B A)

/-- Summing the weak diagonal derivatives recovers the unshifted
Laplacian, without assuming that all right-hand sides are attained. -/
theorem hessian_laplace {v : F} {q : MatrixSpace T} (hq : (D.pair v,q) ∈ secondGraph T) :
    D.poisson (∑ i, -rowEntry T (frame d i) (frame d i) q) v := by
  intro w
  have he := Finset.sum_congr (s₁ := Finset.univ) rfl
    (fun i _ => D.row_load hq (frame d i) (frame d i) w)
  rw [← sum_inner,← sum_inner,directional_sum] at he
  exact he

variable {m : ℝ}

theorem weak_shift [NeZero d] [CompleteSpace F] (ha : 1 ≤ A) (hm : 0 ≤ m)
    (x : Lp ℝ 2 (baseVol T)) : ∃! v, D.poisson (x-m • B.inc v) v := by
  let U : F →L[ℝ] F →L[ℝ] ℝ := (innerSL ℝ).bilinearComp B.inc B.inc
  let G := D.laplaceForm + m • U
  have hg : IsCoercive G := by
    obtain ⟨c,hc,h⟩ := D.laplace_coercive ha
    refine ⟨c,hc,fun v => (h v).trans ?_⟩
    change D.laplaceForm v v ≤ D.laplaceForm v v + m * ⟪B.inc v,B.inc v⟫
    rw [real_inner_self_eq_norm_sq]
    exact le_add_of_nonneg_right (mul_nonneg hm (sq_nonneg _))
  let L := (innerSL ℝ x).comp B.inc
  have h (v : F) : D.poisson (x-m • B.inc v) v ↔ ∀ w, G v w = L w := by
    apply forall_congr'
    intro w
    change ⟪x - m • B.inc v,B.inc w⟫ = ⟪D.grad v,D.grad w⟫ ↔
      ⟪D.grad v,D.grad w⟫ + m*⟪B.inc v,B.inc w⟫ = ⟪x,B.inc w⟫
    rw [inner_sub_left,real_inner_smul_left,sub_eq_iff_eq_add,eq_comm]
  exact ⟨solve _ hg L,(h _).mpr (solve_apply _ hg L),fun v hv => eq_solve _ hg L ((h v).mp hv)⟩

theorem all_shifted [NeZero d] [CompleteSpace F] (ha : 1 ≤ A) (hl : lapRegular T) :
    Dense (D.shifted : Set (Lp ℝ 2 (baseVol T))) := by
  intro x
  obtain ⟨v,hv,_⟩ := D.weak_shift ha (zero_le_one.trans ha) x
  refine subset_closure ⟨v,(D.lap_test.mp hl) v ⟨_,hv⟩,fun w => ?_⟩
  have h := hv w
  rwa [inner_sub_left,real_inner_smul_left,sub_eq_iff_eq_add] at h

#print axioms hessian_laplace
#print axioms weak_shift
#print axioms all_shifted

end Form

end NonLocalLib.Application.I6.Graded.Fifth
