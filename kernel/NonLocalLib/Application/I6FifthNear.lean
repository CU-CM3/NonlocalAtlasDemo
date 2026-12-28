module

public import NonLocalLib.Application.I6FifthPatch
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# A finite graph cover and a uniform inner depth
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

namespace Chart
variable {c : Plane d} (P : Chart T c)

def depth := min P.radius ((P.sheet.lip:ℝ)+1)⁻¹

theorem depth_pos : 0 < P.depth := lt_min P.radius_pos (by positivity)

theorem near {δ : ℝ} (hδ : δ ∈ Ioc (0:ℝ) 1)
    {x y : Plane d} (hx : x ∈ body T) (hy : y ∈ frontier (body T))
    (ho : y ∈ ball c P.radius) (hn : dist x y < δ*P.depth) : x ∈ P.sheet.tube δ := by
  have hd : dist x y ≤ P.radius :=
    (hn.le.trans (mul_le_of_le_one_left P.depth_pos.le hδ.2)).trans (min_le_left _ _)
  have ho' : dist y c < P.radius := ho
  have hc : dist x c ≤ 2*P.radius :=
    (dist_triangle x y c).trans (by linarith only [hd,ho'])
  have hx' : x ∈ ball c P.R := by
    rw [mem_ball]
    unfold radius at hc
    linarith only [hc,P.pos]
  have hy' : y ∈ ball c P.R := by
    rw [mem_ball]
    unfold radius at ho'
    linarith only [ho',P.pos]
  have h₀ : P.sheet.level y = 0 := by
    change P.scale⁻¹ * P.l y = 0
    rw [(P.edge hy').mp hy,mul_zero]
  have h₁ := (P.level_nonneg hx').mp hx
  have h₂ : P.sheet.level x ≤ δ := by
    have hl := P.sheet.regular.dist_le_mul x y
    rw [h₀,dist_zero_right,Real.norm_of_nonneg h₁] at hl
    apply hl.trans
    apply (mul_le_mul (le_add_of_nonneg_right zero_le_one) hn.le dist_nonneg
      (by positivity)).trans
    have hs : P.depth ≤ ((P.sheet.lip:ℝ)+1)⁻¹ := min_le_right _ _
    rw [mul_left_comm]
    exact mul_le_of_le_one_right hδ.1.le ((mul_le_mul_of_nonneg_left hs
      (by positivity)).trans_eq (mul_inv_cancel₀ (by positivity)))
  refine ⟨⟨?_,?_⟩,h₁,h₂⟩
  · change dist (P.sheet.foot x) c ≤ 3*P.radius
    apply (dist_triangle _ x c).trans
    rw [dist_eq_norm,Sheet.foot,sub_sub_cancel_left,norm_neg]
    linarith only [hc,P.short (t := P.sheet.level x) ⟨h₁,h₂.trans hδ.2⟩]
  have he := P.sheet.foot_zero x
  change P.scale⁻¹ * P.l (P.sheet.foot x) = 0 at he
  exact (mul_eq_zero.mp he).resolve_left (inv_ne_zero P.scale_pos.ne')

#print axioms near

end Chart

end NonLocalLib.Application.I6.Graded.Fifth
