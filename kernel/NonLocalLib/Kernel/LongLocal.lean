module
public import NonLocalLib.Kernel.LongProbe
public import NonLocalLib.Kernel.ProbeLocal
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Shifted vector probes with a common compact support
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Kernel.BondPassage
open MeasureTheory Filter Topology Set Metric
open scoped ENNReal NNReal RealInnerProductSpace
open NonLocalLib.Kernel.SliceLimit
variable {f p J : ℝ → ℝ} {a b s t r C B K M ε η : ℝ} {m : ℕ}
variable {d : ℕ} {q x ξ : Body d} {U : Set (Body d)} {φ : Body d → Body d}
    {L : Body d → ℝ} {δ : ℕ → ℝ} {μ : Measure (Body d)}
    {G : Body d → Body d →L[ℝ] Body d}

theorem derivative_near (hU : IsOpen U) (hk : HasCompactSupport φ) (hs : tsupport φ ⊆ U) :
    ∃ r > (0:ℝ), ∀ x ∉ U, ∀ y, dist y x ≤ r → fderiv ℝ φ y = 0 := by
  obtain ⟨r,hr,h⟩ := hk.exists_cthickening_subset_open hU hs
  refine ⟨r,hr,fun x hx y hy => ?_⟩
  by_contra hn
  exact hx (h (mem_cthickening_of_dist_le x y _ _
    (tsupport_fderiv_subset ℝ (subset_tsupport _ hn)) (by rwa [dist_comm])))

theorem long_local (hq : ‖q‖ = 1) (hU : IsOpen U)
    (hφ : ContDiff ℝ 1 φ) (hk : HasCompactSupport φ) (hs : tsupport φ ⊆ U) (hη : 0 < η) :
    ∃ r > (0:ℝ), ∀ ξ : Body d, ‖ξ‖ ≤ 1 → L ξ ∈ Ioc (0:ℝ) 1 →
      ∀ ε ∈ Ioc 0 r, ∀ x, ∀ t : ℝ, 0 ≤ t → t ≤ r →
      |longProbe q L ε φ (step t (ξ,x)) - ⟪fderiv ℝ φ x (direction q ξ),direction q ξ⟫| ≤ η ∧
        (x ∉ U → longProbe q L ε φ (step t (ξ,x)) = 0) := by
  obtain ⟨s,hs₀,hzero⟩ := derivative_near hU hk hs
  obtain ⟨b,hb,hcont⟩ := Metric.uniformContinuous_iff.mp
    ((hk.fderiv ℝ).uniformContinuous_of_continuous (hφ.continuous_fderiv one_ne_zero)) η hη
  refine ⟨min s b / 3,by positivity,?_⟩
  intro ξ hξ hl ε he x t ht ht'
  obtain ⟨u,hu,h⟩ := long_probe_slope hφ he.1 hl.1 q (x + t • ξ)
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
  change |longProbe q L ε φ (ξ,x+t • ξ) - ⟪fderiv ℝ φ x (direction q ξ),direction q ξ⟫| ≤ η ∧
    (x ∉ U → longProbe q L ε φ (ξ,x+t • ξ) = 0)
  rw [h,← inner_sub_left]
  constructor
  · refine (long_op (fderiv ℝ φ y - fderiv ℝ φ x) hq ξ).trans ?_
    rw [← dist_eq_norm]
    exact (hcont hy.2).le
  intro hx
  change ⟪fderiv ℝ φ y (direction q ξ),direction q ξ⟫ = 0
  rw [hzero x hx y hy.1]
  exact inner_zero_left _

#print axioms derivative_near
#print axioms long_local

end NonLocalLib.Kernel.BondPassage
