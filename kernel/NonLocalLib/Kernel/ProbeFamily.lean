module
public import NonLocalLib.Kernel.ProbeLocal
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# A family of admissible test quotients including both horizon conventions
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

theorem smooth_family (hq : ‖q‖ = 1) (hU : IsOpen U)
    (hφ : ContDiff ℝ 1 φ) (hk : HasCompactSupport φ) (hs : tsupport φ ⊆ U)
    (hr : ∀ᵐ ξ ∂μ, radius ξ ≤ 1)
    (hl : Measurable L) (hL : ∀ ξ, radius ξ ≤ 1 → L ξ ∈ Ioc (0:ℝ) 1)
    (hd : ∀ n, 0 < δ n) (ht : Tendsto δ atTop (𝓝 0)) :
    ∃ M, TestFamily μ U (fun n => probe q L (δ n) φ) (along q (gradient φ)) M := by
  obtain ⟨M,hM⟩ := (grad_compact hk).exists_bound_of_continuous (grad_cont hφ)
  refine ⟨M,fun n => probe_meas q hl (δ n) hφ.continuous,
    along_meas q (grad_cont hφ).measurable,?_,?_,?_⟩
  · intro n
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae hr] with y hy
    exact probe_bound hq hφ hM (hd n) (hL y.1 hy).1 y.2
  · exact .of_forall fun y => (along_bound hq _ y).trans (hM _)
  intro η hη
  obtain ⟨r,hr',h⟩ := probe_local (L := L) hq hU hφ hk hs hη
  refine ⟨r,hr',?_⟩
  filter_upwards [ht.eventually (gt_mem_nhds hr')] with n hn
  filter_upwards [hr] with ξ hξ
  exact h ξ ((norm_le_radius ξ).trans hξ) (hL ξ hξ) (δ n) ⟨hd n,hn.le⟩

theorem chord_probe (ε : ℝ) (φ : Body d → ℝ) (q : Body d) (y : Pair d) :
    forceAt (transverse d) p ε w y * chord (transverse d) ε φ y =
      forceAt (transverse d) p ε w y * probe q radius ε φ y := by
  by_cases h : y.1 = 0
  · simp [forceAt,stress,chord,h]
  congr 1
  unfold chord probe
  rw [transverse_increment]
  have hn : ‖y.1‖ ≠ 0 := norm_ne_zero_iff.mpr h
  simp only [direction,radius,ite_eq_right h,mul_smul,smul_inv_smul₀ hn]

#print axioms smooth_family
#print axioms chord_probe

end NonLocalLib.Kernel.BondPassage
