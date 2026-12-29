module
public import NonLocalLib.Application.I6EntryNorms
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# I6 · A quantitative coefficient comparison with a constant scalar reference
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

variable (D : Form T B A)
def nearScalar (c δ : ℝ) : Prop :=
  ∀ᵐ x ∂baseVol T, ‖D.diffusion x - c • ContinuousLinearMap.id ℝ (Plane d)‖ ≤ δ

namespace Entries
variable {D : Form T B A} (M : D.Entries)
variable {c δ : ℝ}

theorem basis_match {x : Plane d} (hx : x ∈ body T) (i j : Fin d) :
    ⟪D.diffusion x (frame d j),frame d i⟫ = M.a i j x := by
  have hf (j k : Fin d) : frame d j k = if k = j then 1 else 0 := by
    rw [← comp_frame]
    by_cases h : k = j
    · subst k
      rw [real_inner_self_eq_norm_sq,(frame d).norm_eq_one,one_pow,ite_eq_left rfl]
    rw [ite_eq_right h]
    exact (frame d).orthonormal.inner_eq_zero h
  rw [M.matchOn x hx]
  simp only [hf,mul_ite,mul_zero,mul_one]
  simp

theorem entry_deviation (hd : D.nearScalar c δ) (i j : Fin d) :
    ∀ᵐ x ∂baseVol T, |M.a i j x - (if i = j then c else 0)| ≤ δ := by
  filter_upwards [hd,ae_restrict_mem (compact_body T).measurableSet] with x hu hx
  have hh := (entry_bound (D.diffusion x - c • ContinuousLinearMap.id ℝ (Plane d)) i j).trans hu
  change |⟪D.diffusion x (frame d j) - c • frame d j,frame d i⟫| ≤ δ at hh
  rw [inner_sub_left,real_inner_smul_left,M.basis_match hx] at hh
  by_cases h : i = j
  · subst i
    rw [ite_eq_left rfl]
    simpa only [real_inner_self_eq_norm_sq,(frame d).norm_eq_one,one_pow,mul_one] using hh
  simpa only [ite_eq_right h,(frame d).orthonormal.inner_eq_zero (Ne.symm h),mul_zero] using hh

theorem defect_bound (hd : D.nearScalar c δ) (hδ : 0 ≤ δ)
    {v : F} {q : MatrixSpace T} (hq : (D.pair v,q) ∈ secondGraph T)
    (i j : Fin d) (z : Lp (Plane d) 2 (baseVol T))
    (hz : ∀ᵐ x ∂baseVol T,
      z x = M.a i j x • directionalFlux T (frame d i) (frame d j) (D.grad v) x)
    (w : F) :
    |⟪z,D.grad w⟫ - ⟪(if i = j then c else 0) •
      directionalFlux T (frame d i) (frame d j) (D.grad v),D.grad w⟫| ≤
        (δ*‖q‖ + M.l*‖D.grad v‖)*‖B.inc w‖ := by
  let a := if i = j then c else 0
  let u := directionalFlux T (frame d i) (frame d j) (D.grad v)
  have hl : LipschitzWith M.l (fun x => M.a i j x - a) := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    rw [dist_sub_right]
    exact (M.lip i j).dist_le_mul x y
  have hm : ∀ᵐ x ∂baseVol T, (z - a • u) x = (M.a i j x - a) • u x := by
    filter_upwards [hz,Lp.coeFn_sub z (a • u),Lp.coeFn_smul a u] with x hx hy ht
    rw [hy,Pi.sub_apply,hx,ht,Pi.smul_apply,sub_smul]
  rw [← inner_sub_left]
  have ht := D.flux_bound (D.row_load hq (frame d i) (frame d j)) hl hδ
    (M.entry_deviation hd i j) hm w
  rw [norm_neg] at ht
  exact ht.trans (mul_le_mul_of_nonneg_right (add_le_add
    (mul_le_mul_of_nonneg_left (entry_norm T q i j) hδ)
    (mul_le_mul_of_nonneg_left (directional_norm T (D.grad v) i j) M.l.coe_nonneg)) (norm_nonneg _))

#print axioms basis_match
#print axioms entry_deviation
#print axioms defect_bound

end Entries

end Form

end NonLocalLib.Application.I6.Graded.Fifth
