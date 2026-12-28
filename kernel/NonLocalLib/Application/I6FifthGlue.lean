module

public import NonLocalLib.Application.I6FifthPhysical
public import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Gluing a uniform pointwise Lipschitz bound along straight lines
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.I6.Graded.Fifth
open MeasureTheory Filter Topology Set Metric
open scoped ENNReal NNReal RealInnerProductSpace
open H7Continue Reference
variable {d : ℕ}

theorem local_to_global {k : ℝ≥0} (g : Plane d → ℝ)
    (hl : ∀ x, ∀ᶠ y in 𝓝 x, dist (g y) (g x) ≤ k*dist y x) :
    LipschitzWith k g := by
  have hc : Continuous g := by
    refine continuous_iff_continuousAt.mpr fun x => tendsto_iff_dist_tendsto_zero.mpr ?_
    have he := (continuous_id.dist (continuous_const (y := x))).tendsto x
    apply squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg) (hl x)
    simpa using he.const_mul (k:ℝ)
  refine LipschitzWith.of_dist_le_mul fun x y => ?_
  let z (t : ℝ) := y + t • (x-y)
  have hz : Continuous z := by unfold z; fun_prop
  let S := {t : ℝ | dist (g (z t)) (g y) ≤ t * (k * dist x y)}
  have hs : IsClosed S :=
    isClosed_le ((hc.comp hz).dist continuous_const) (continuous_id.mul continuous_const)
  have h₀ : 0 ∈ S := by simp [S,z]
  have ht : Icc (0:ℝ) 1 ⊆ S := by
    apply (hs.inter isClosed_Icc).Icc_subset_of_forall_mem_nhdsWithin h₀
    rintro t ⟨h,_⟩
    have he : ∀ᶠ u in 𝓝 t, dist (g (z u)) (g (z t)) ≤ k * dist (z u) (z t) :=
      (hz.tendsto t).eventually (hl (z t))
    filter_upwards [he.filter_mono nhdsWithin_le_nhds,self_mem_nhdsWithin] with u hu huts
    have hd : dist (z u) (z t) = (u-t)*dist x y := by
      rw [dist_eq_norm,show z u-z t = (u-t) • (x-y) by unfold z; rw [add_sub_add_left_eq_sub,sub_smul],
        norm_smul,Real.norm_of_nonneg (sub_nonneg.mpr (show t < u from huts).le),dist_eq_norm]
    change dist (g (z u)) (g y) ≤ _
    apply (dist_triangle _ (g (z t)) _).trans
    rw [hd] at hu
    exact (add_le_add hu h).trans_eq (by ring)
  have he := ht (show (1:ℝ) ∈ Icc 0 1 from ⟨zero_le_one,le_rfl⟩)
  simpa [S,z] using he

#print axioms local_to_global

end NonLocalLib.Application.I6.Graded.Fifth
