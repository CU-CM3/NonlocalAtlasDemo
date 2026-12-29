module
public import NonLocalLib.Kernel.ProbeGradient
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Uniform localization of translated test differences
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Kernel.BondPassage
open MeasureTheory Filter Topology Set Metric
open scoped ENNReal NNReal RealInnerProductSpace
open NonLocalLib.Kernel.SliceLimit
variable {f p J : ℝ → ℝ} {a b s t r C B K M ε η : ℝ} {m : ℕ}
variable {d : ℕ} {U : Set (Body d)} {δ : ℕ → ℝ}
  {q x ξ : Body d} {G : Body d → Body d} {w : Body d → ℝ}
  {μ : Measure (Body d)}
variable {φ : Body d → ℝ} {L : Body d → ℝ}

theorem probe_local (hq : ‖q‖ = 1) (hU : IsOpen U)
    (hφ : ContDiff ℝ 1 φ) (hk : HasCompactSupport φ) (hs : tsupport φ ⊆ U) (hη : 0 < η) :
    ∃ r > (0:ℝ), ∀ ξ : Body d, ‖ξ‖ ≤ 1 → L ξ ∈ Ioc (0:ℝ) 1 →
      ∀ ε ∈ Ioc 0 r, ∀ x, ∀ t : ℝ, 0 ≤ t → t ≤ r →
      |probe q L ε φ (step t (ξ,x)) - along q (gradient φ) (ξ,x)| ≤ η ∧
        (x ∉ U → probe q L ε φ (step t (ξ,x)) = 0) := by
  obtain ⟨s,hs₀,hzero⟩ := grad_near hU hk hs
  obtain ⟨b,hb,hcont⟩ := Metric.uniformContinuous_iff.mp
    ((grad_compact hk).uniformContinuous_of_continuous (grad_cont hφ)) η hη
  refine ⟨min s b / 3,by positivity,?_⟩
  intro ξ hξ hl ε he x t ht ht'
  obtain ⟨u,hu,h⟩ := probe_slope hφ he.1 hl.1 q (x + t • ξ)
  let y := x + t • ξ + u • direction q ξ
  have hy : dist y x ≤ s ∧ dist y x < b := by
    have hd : dist y x ≤ t + u := by
      rw [dist_eq_norm]
      unfold y
      rw [add_assoc,add_sub_cancel_left]
      refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
      · rw [norm_smul,Real.norm_of_nonneg ht]
        exact mul_le_of_le_one_right ht hξ
      rw [norm_smul,dir_unit hq,mul_one,Real.norm_of_nonneg hu.1.le]
    have hu' := hu.2.trans_le ((mul_le_of_le_one_right he.1.le hl.2).trans he.2)
    constructor <;> linarith [min_le_left s b,min_le_right s b]
  change |probe q L ε φ (ξ,x+t • ξ) - ⟪gradient φ x,direction q ξ⟫| ≤ η ∧
    (x ∉ U → probe q L ε φ (ξ,x+t • ξ) = 0)
  rw [h,← inner_sub_left]
  constructor
  · refine (abs_real_inner_le_norm _ _).trans ?_
    rw [dir_unit hq,mul_one,← dist_eq_norm]
    exact (hcont hy.2).le
  intro hx
  change ⟪gradient φ y,direction q ξ⟫ = 0
  rw [hzero x hx y hy.1,inner_zero_left]

#print axioms probe_local

end NonLocalLib.Kernel.BondPassage
