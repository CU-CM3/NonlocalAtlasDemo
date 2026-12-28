module

public import NonLocalLib.Application.I6HeightTest
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# I6 · Admissible data and the necessary height multiplier

Compare an unbounded family of conforming discretizations at half order with one normalized eigenmode. The implication is independent of the refinement strategy.
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.I6.Graded.Fifth

open MeasureTheory Set Filter Topology
open scoped RealInnerProductSpace ENNReal
open NonLocalLib.Kernel.Extension NonLocalLib.Kernel.Energy
open Cylinder Mesh Real


variable {s m k Y : ℝ}
    {H F E : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {B : Base H F}
    [CompleteSpace H] [CompleteSpace E]
    {V : Submodule ℝ E} [V.HasOrthogonalProjection]

def singleState (B : Base H F) (i : ℕ) :=
  (B.e i ^ (1/2:ℝ))⁻¹ • B.basis i

omit [CompleteSpace H] in
theorem admissible_mode (B : Base H F) (i : ℕ) :
    B.sob (1-1/2) (B.basis i) (Real.sqrt (B.e i ^ (1-1/2:ℝ))) ∧
      fractional B.basis B.e (1/2) (B.basis i) (singleState B i) := by
  have hp := B.e_pos i
  have hc (j) : ⟪B.basis j,B.basis i⟫ = if j = i then (1:ℝ) else 0 :=
    orthonormal_iff_ite.mp B.basis.orthonormal _ _
  refine ⟨⟨Real.sqrt_nonneg _,fun S => ?_⟩,?_,?_⟩
  · rw [Real.sq_sqrt (by positivity)]
    simp only [hc,ite_pow,one_pow,zero_pow (by decide : 2 ≠ 0),mul_ite,mul_one,mul_zero,Finset.sum_ite_eq']
    split
    · exact le_rfl
    positivity
  · apply summable_of_ne_finset_zero (s:={i})
    intro j hj
    change B.e j^(1/2:ℝ) * ⟪B.basis j,singleState B i⟫^2 = 0
    have hn : j ≠ i := by simpa using hj
    simp [singleState,real_inner_smul_right,hc,hn]
  funext j
  change B.e j^(1/2:ℝ) * ⟪B.basis j,singleState B i⟫ = ⟪B.basis j,B.basis i⟫
  rw [singleState,real_inner_smul_right,hc]
  split
  · subst j
    rw [mul_one,mul_inv_cancel₀ (by positivity)]
  simp

-- claim: I6-t5-3@1
/-- Necessary multiplier in (5.9) at s=1/2. If the requested rate
holds with a uniform constant for one fixed eigenmode at arbitrarily
large counts, then Y = a log N must satisfy the following restriction.
The truncated-state bound (5.8) is not used. -/
theorem height_multiplier (B : Base H F) (i n : ℕ) (a C : ℝ)
    (h : ∃ᶠ N : ℝ in atTop, ∃ (W : Type*) (_n : NormedAddCommGroup W)
        (_ip : InnerProductSpace ℝ W) (_c : CompleteSpace W) (D : Slab B W (1/2) (a*Real.log N)) (V : Submodule ℝ W)
        (_q : V.HasOrthogonalProjection),
      ‖singleState B i - discrete D.J V (B.basis i)‖ ≤
        C*countRate (a*Real.log N) (2*(1/2)) (1+1/2) N n) :
    (1+1/2)/((n:ℝ)+1) ≤ 2*Real.sqrt (B.e i)*a := by
  by_contra! he
  have hk := Real.sqrt_pos.mpr (B.e_pos i)
  have hl := rate_comparison he (Real.sqrt (B.e i)*C)
  obtain ⟨N,⟨W,_,_,_,D,V,hv,hb⟩,hh⟩ := (h.and_eventually hl).exists
  have ht := mode_tail D V hk (Real.sq_sqrt (B.e_pos i).le) (admissible_mode B i).2
  apply hh.not_ge
  apply ht.trans
  rw [mul_assoc]
  rw [countRate,show 2*(1/2:ℝ)=1 by norm_num,Real.rpow_one] at hb
  exact mul_le_mul_of_nonneg_left hb hk.le

#print axioms height_multiplier

end NonLocalLib.Application.I6.Graded.Fifth
