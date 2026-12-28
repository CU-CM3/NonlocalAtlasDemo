module

public import NonLocalLib.Application.I6FifthSobolev
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Extending a linearly bounded graph from a dense family
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.I6.Graded.Fifth
open MeasureTheory Filter Topology Set Metric
open scoped ENNReal NNReal RealInnerProductSpace
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    {r : ℝ} (S : Submodule ℝ (E × F))
    (bound : ∀ z ∈ S, ‖z.2‖^2 ≤ r * ‖z.1‖^2)
    (dense : Dense (Prod.fst '' (S : Set (E × F))))

include bound in
omit [CompleteSpace F] in
theorem bound_closure (z : E × F) (hz : z ∈ S.topologicalClosure) :
    ‖z.2‖ ≤ Real.sqrt r * ‖z.1‖ := by
  have hc : IsClosed {p : E × F | ‖p.2‖^2 ≤ r*‖p.1‖^2} :=
    isClosed_le (continuous_snd.norm.pow 2) (continuous_const.mul (continuous_fst.norm.pow 2))
  have he : ‖z.2‖^2 ≤ r * ‖z.1‖^2 := closure_minimal (fun x h => bound x h) hc hz
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow]
  have hr : r ≤ Real.sqrt r ^ 2 := by
    rcases le_total r 0 with h|h
    · exact h.trans (sq_nonneg _)
    exact (Real.sq_sqrt h).symm.le
  exact he.trans (mul_le_mul_of_nonneg_right hr (sq_nonneg _))

include bound dense in
theorem closure_total (x : E) : ∃ y, (x,y) ∈ S.topologicalClosure := by
  obtain ⟨f,hf,ht⟩ := mem_closure_iff_seq_limit.mp (dense x)
  choose z hz he using hf
  have h (n m) : ‖(z n).2-(z m).2‖ ≤ Real.sqrt r * ‖f n-f m‖ := by
    rw [← he n,← he m]
    exact bound_closure S bound _ (S.le_topologicalClosure (S.sub_mem (hz n) (hz m)))
  have hq : CauchySeq (fun n => (z n).2) := by
    rw [Metric.cauchySeq_iff]
    intro ε hε
    have hp : Tendsto (fun t : ℝ => Real.sqrt r*t) (𝓝 0) (𝓝 0) := by
      simpa using (tendsto_id : Tendsto (fun x : ℝ => x) (𝓝 0) (𝓝 0)).const_mul (Real.sqrt r)
    obtain ⟨δ,hδ,hd⟩ := Metric.eventually_nhds_iff.mp (hp.eventually (gt_mem_nhds hε))
    obtain ⟨k,hk⟩ := Metric.cauchySeq_iff.mp ht.cauchySeq δ hδ
    refine ⟨k,fun m hm n hn => ?_⟩
    rw [dist_eq_norm]
    apply (h m n).trans_lt
    apply hd
    rw [Real.dist_eq,sub_zero,abs_of_nonneg (norm_nonneg _),← dist_eq_norm]
    exact hk m hm n hn
  obtain ⟨y,hy⟩ := cauchySeq_tendsto_of_complete hq
  refine ⟨y,mem_closure_of_tendsto (ht.prodMk_nhds hy) ?_⟩
  exact Eventually.of_forall fun n => by rw [← he]; exact hz n

include bound dense in
theorem extend_graph : ∃ P : E →L[ℝ] F, ∀ z ∈ S, P z.1 = z.2 := by
  choose p hp using closure_total S bound dense
  have hu (x y) (h : (x,y) ∈ S.topologicalClosure) : p x = y := by
    have he := bound_closure S bound _ (S.topologicalClosure.sub_mem (hp x) h)
    change ‖p x - y‖ ≤ Real.sqrt r * ‖x-x‖ at he
    rw [sub_self,norm_zero,mul_zero] at he
    exact sub_eq_zero.mp (norm_le_zero_iff.mp he)
  let L : E →ₗ[ℝ] F := {
    toFun := p
    map_add' := fun x y => hu _ _ (S.topologicalClosure.add_mem (hp x) (hp y))
    map_smul' := fun a x => hu _ _ (S.topologicalClosure.smul_mem a (hp x)) }
  exact ⟨L.mkContinuous _ (fun x => bound_closure S bound _ (hp x)),
    fun _ h => hu _ _ (S.le_topologicalClosure h)⟩

#print axioms extend_graph

end NonLocalLib.Application.I6.Graded.Fifth
