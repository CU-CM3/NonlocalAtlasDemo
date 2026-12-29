module
public import NonLocalLib.Kernel.ProbeSlope
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Continuous bounded gradients and the support of interior tests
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

theorem grad_cont (hφ : ContDiff ℝ 1 φ) : Continuous (gradient φ) :=
  (InnerProductSpace.toDual ℝ (Body d)).symm.continuous.comp
    (hφ.continuous_fderiv one_ne_zero)

theorem grad_compact (hk : HasCompactSupport φ) : HasCompactSupport (gradient φ) :=
  (hk.fderiv ℝ).comp_left (map_zero (InnerProductSpace.toDual ℝ (Body d)).symm)

theorem grad_near (hU : IsOpen U) (hk : HasCompactSupport φ) (hs : tsupport φ ⊆ U) :
    ∃ r > (0:ℝ), ∀ x ∉ U, ∀ y, dist y x ≤ r → gradient φ y = 0 := by
  obtain ⟨r,hr,h⟩ := hk.exists_cthickening_subset_open hU hs
  refine ⟨r,hr,fun x hx y hy => ?_⟩
  have hz : fderiv ℝ φ y = 0 := by
    by_contra hn
    exact hx (h (mem_cthickening_of_dist_le x y _ _
      (tsupport_fderiv_subset ℝ (subset_tsupport _ hn)) (by rwa [dist_comm])))
  simp [gradient,hz]

theorem grad_mem (hφ : ContDiff ℝ 1 φ) (hk : HasCompactSupport φ) (U : Set (Body d)) :
    MemLp (gradient φ) 2 (volume.restrict U) := by
  obtain ⟨M,hM⟩ := (grad_compact hk).exists_bound_of_continuous (grad_cont hφ)
  exact (grad_compact hk).memLp_of_bound (grad_cont hφ).aestronglyMeasurable M (.of_forall hM)

theorem probe_bound (hq : ‖q‖ = 1) (hφ : ContDiff ℝ 1 φ)
    (hb : ∀ x, ‖gradient φ x‖ ≤ M) (he : 0 < ε) (hl : 0 < L ξ) (x : Body d) :
    |probe q L ε φ (ξ,x)| ≤ M := by
  obtain ⟨t,_,ht⟩ := probe_slope hφ he hl q x
  rw [ht]
  exact (abs_real_inner_le_norm _ _).trans (by rw [dir_unit hq,mul_one]; exact hb _)

#print axioms grad_cont
#print axioms grad_compact
#print axioms grad_near
#print axioms grad_mem
#print axioms probe_bound

end NonLocalLib.Kernel.BondPassage
