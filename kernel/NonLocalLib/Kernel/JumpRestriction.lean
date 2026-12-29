module
public import NonLocalLib.Kernel.LocalTraces
public import NonLocalLib.Kernel.TraceLinear
public import NonLocalLib.Kernel.UniqueCap
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Localizing distribution tests and splitting the jump measure of a zero extension
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Kernel.Slicing
open MeasureTheory Filter Topology Set Metric
open scoped ENNReal NNReal RealInnerProductSpace
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {F : Type*} [NormedAddCommGroup F]
  {w : E → F} {U O : Set E}

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] in
theorem test_intersection (μ : Measure E) (hU : IsOpen U)
    {f : E → ℝ} (hf : ∀ x ∉ U, f x = 0) (S : Set E) :
    (∫ x in U ∩ S, f x ∂μ) = ∫ x in S, f x ∂μ := by
  rw [← Measure.restrict_restrict hU.measurableSet]
  exact setIntegral_eq_integral_of_forall_compl_eq_zero hf

theorem restrict_genuine_jump (w : E → F) (hi : U ⊆ O) :
    genuineJump U w = U ∩ genuineJump O w := by
  ext x
  exact ⟨fun h => ⟨h.1,hi h.1,h.2⟩,fun h => ⟨h.1,h.2.2⟩⟩

theorem support_jumps (hz : ∀ x ∉ U, w x = 0) :
    genuineJump O w ⊆ closure U := by
  rintro x ⟨_,n,p,m,hn,hpm,hp,hm⟩
  by_contra h
  have hc : w =ᵐ[volume.restrict (closure U)ᶜ] (fun _ => (0 : F)) := by
    filter_upwards [ae_restrict_mem isClosed_closure.measurableSet.compl] with y hy
    exact hz y (fun h => hy (subset_closure h))
  have hh := fun {n : E} {c : F} (he : ‖n‖ = 1) (ht : capTrace w x n c) =>
    capTrace.unique_same (integrable_zero E F volume)
      (ht.congr_on isClosed_closure.isOpen_compl h hc) (capTrace.zero x n) he
  exact hpm ((hh hn hp).trans (hh (by simpa using hn) hm).symm)

theorem split_jump_measure (μ : Measure E) (hU : IsOpen U) (hi : closure U ⊆ O)
    (hz : ∀ x ∉ U, w x = 0) :
    μ (genuineJump O w) = μ (genuineJump U w) + μ (genuineJump univ w ∩ frontier U) := by
  have he : genuineJump O w \ U = genuineJump univ w ∩ frontier U := by
    rw [frontier,hU.interior_eq]
    ext x
    exact ⟨fun h => ⟨⟨mem_univ _,h.1.2⟩,support_jumps hz h.1,h.2⟩,
      fun h => ⟨⟨hi h.2.1,h.1.2⟩,h.2.2⟩⟩
  rw [restrict_genuine_jump w (subset_closure.trans hi),inter_comm U,← he]
  exact (measure_inter_add_sdiff _ hU.measurableSet).symm

#print axioms test_intersection
#print axioms restrict_genuine_jump
#print axioms support_jumps
#print axioms split_jump_measure

end NonLocalLib.Kernel.Slicing
