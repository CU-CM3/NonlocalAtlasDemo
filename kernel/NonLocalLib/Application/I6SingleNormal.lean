module
public import NonLocalLib.Application.I6DefectSize
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# I6 · Transport of a single missing direction by the adjoint load map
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
namespace Form.Transport

variable [CompleteSpace F] {D : Form T B A} (R : D.Transport)

def pull (p : Lp ℝ 2 (baseVol T)) := R.e.toContinuousLinearMap.adjoint p

theorem pull_inner (x p : Lp ℝ 2 (baseVol T)) : ⟪x,R.pull p⟫ = ⟪R.e x,p⟫ :=
  R.e.toContinuousLinearMap.adjoint_inner_right _ _

theorem pull_nonzero {p : Lp ℝ 2 (baseVol T)} (hp : p ≠ 0) : R.pull p ≠ 0 := by
  intro hz
  have h := R.pull_inner (R.e.symm p) p
  rw [R.e.apply_symm_apply,hz,inner_zero_right,real_inner_self_eq_norm_sq] at h
  exact hp (norm_eq_zero.mp (sq_eq_zero_iff.mp h.symm))

theorem pulled_data [NeZero d] (ha : 1 ≤ A) {p : Lp ℝ 2 (baseVol T)}
    (hl : ∀ x, x ∈ lapStrongData T ↔ ⟪x,p⟫ = 0) (y : Lp ℝ 2 (baseVol T)) :
    y ∈ D.loads ↔ ⟪y,R.pull p⟫ = 0 := by
  rw [← R.strong_data ha,hl,R.pull_inner]

include R in
theorem normal [NeZero d] (ha : 1 ≤ A) {p : Lp ℝ 2 (baseVol T)} (hp : p ≠ 0)
    (hl : ∀ x, x ∈ lapStrongData T ↔ ⟪x,p⟫ = 0) :
    ∃ z ∈ D.loadsᗮ, ‖z‖ = 1 ∧ ∀ v ∈ D.loadsᗮ, ∃ c : ℝ, v = c • z := by
  let z := ‖R.pull p‖⁻¹ • R.pull p
  have hn := norm_pos_iff.mpr (R.pull_nonzero hp)
  have h₁ : ‖z‖ = 1 := by
    unfold z
    rw [norm_smul,Real.norm_of_nonneg (inv_pos.mpr hn).le,inv_mul_cancel₀ hn.ne']
  have hm (x) : x ∈ D.loads ↔ ⟪x,z⟫ = 0 := by
    unfold z
    rw [R.pulled_data ha hl,real_inner_smul_right,mul_eq_zero,or_iff_right (inv_pos.mpr hn).ne']
  have hz : z ∈ D.loadsᗮ := fun x hx => (hm x).mp hx
  refine ⟨z,hz,h₁,fun v hv => ⟨⟪v,z⟫,?_⟩⟩
  have hx : v - ⟪v,z⟫ • z ∈ D.loads := by
    rw [hm,inner_sub_left,real_inner_smul_left,real_inner_self_eq_norm_sq,h₁,one_pow,mul_one,sub_self]
  have ho : v - ⟪v,z⟫ • z ∈ D.loadsᗮ := D.loadsᗮ.sub_mem hv (D.loadsᗮ.smul_mem _ hz)
  have he := ho _ hx
  rw [real_inner_self_eq_norm_sq] at he
  exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp he))

#print axioms pull_inner
#print axioms pull_nonzero
#print axioms pulled_data
#print axioms normal

end Form.Transport

end NonLocalLib.Application.I6.Graded.Fifth
