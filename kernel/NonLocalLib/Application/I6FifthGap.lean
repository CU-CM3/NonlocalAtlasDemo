module

public import NonLocalLib.Application.I6FifthPairing
public import NonLocalLib.Application.I6FifthInjection
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# A Lipschitz scalar diffusion and its principal-part gap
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

/-- The coefficient matrix is a scalar times the identity. Only
Lipschitz regularity on the closed base is assumed. -/
def scalarDiffusion := ∃ (a : Plane d → ℝ) (k : ℝ≥0), LipschitzOnWith k a (body T) ∧
  ∀ᵐ x ∂baseVol T, ∀ v : Plane d, D.diffusion x v = a x • v

structure Gap (D : Form T B A) where
  c : Plane d → ℝ
  k : ℝ≥0
  θ : ℝ
  nonneg : 0 ≤ θ
  strict : θ < A
  lip : LipschitzWith k c
  cap : ∀ᵐ x ∂baseVol T, |c x| ≤ θ
  diagonal : ∀ᵐ x ∂baseVol T, ∀ v : Plane d, ⟪v,D.diffusion x v⟫ = (A-c x)*‖v‖^2

theorem gap_exists [NeZero d] (hi : D.scalarDiffusion) (ha : 1 ≤ A) : Nonempty (Gap D) := by
  obtain ⟨a,k,hk,h⟩ := hi
  obtain ⟨g,hg,he⟩ := hk.extend_real
  have hp := zero_lt_one.trans_le ha
  have hc : LipschitzWith k (fun x => A-g x) := by
    refine LipschitzWith.of_dist_le_mul fun x y => ?_
    rw [dist_sub_left]
    exact hg.dist_le_mul x y
  have hs : ∀ᵐ x ∂baseVol T, ∀ v : Plane d, ⟪v,D.diffusion x v⟫ = g x * ‖v‖^2 := by
    filter_upwards [h,ae_restrict_mem (compact_body T).measurableSet] with x hx hx'
    intro v
    rw [hx v,real_inner_smul_right,real_inner_self_eq_norm_sq,he hx']
  refine ⟨_,_,A-A⁻¹,sub_nonneg.mpr ((inv_le_one_of_one_le₀ ha).trans ha),
    sub_lt_self _ (inv_pos.mpr hp),hc,?_,?_⟩
  · let e := frame d (0:Fin d)
    have he : ‖e‖ = 1 := (frame d).norm_eq_one _
    filter_upwards [hs,D.elliptic,D.bounded] with x hx hl hu
    have h₁ := hl e
    have h₂ := hu e
    rw [hx e,he,one_pow,mul_one] at h₁
    rw [hx e,he,one_pow,mul_one,mul_one] at h₂
    rw [abs_of_nonneg (sub_nonneg.mpr h₂)]
    exact sub_le_sub_left (by rw [← one_div,div_le_iff₀ hp,mul_comm]; exact h₁) _
  filter_upwards [hs] with x hx
  intro v
  rw [sub_sub_cancel,hx]

#print axioms gap_exists

end Form

end NonLocalLib.Application.I6.Graded.Fifth
