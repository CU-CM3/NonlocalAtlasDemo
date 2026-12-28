module

public import NonLocalLib.Application.I6FifthShift
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Closed range of the strong realization under assumption (3.3)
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

variable [CompleteSpace F]

theorem hess_diff (he : Elliptic D) {x y : Lp ℝ 2 (baseVol T)} {u v : MatrixSpace T}
    (hx : (D.pair (B.inc.adjoint x),u) ∈ secondGraph T)
    (hy : (D.pair (B.inc.adjoint y),v) ∈ secondGraph T) :
    ‖u-v‖^2 ≤ A * ‖x-y‖^2 := by
  apply he (B.inc.adjoint (x-y)) (u-v) _ (x-y)
  · exact fun w => B.inc.adjoint_inner_left _ _
  simp only [pair,map_sub]
  exact (secondGraph T).sub_mem hx hy

theorem loads_closed (he : Elliptic D) :
    IsClosed (D.loads : Set (Lp ℝ 2 (baseVol T))) := by
  rw [← closure_subset_iff_isClosed]
  intro x hx
  obtain ⟨f,hf,ht⟩ := mem_closure_iff_seq_limit.mp hx
  have hd (n : ℕ) : ∃ q, (D.pair (B.inc.adjoint (f n)),q) ∈ secondGraph T := hf n
  choose q hq using hd
  have hc : CauchySeq q := by
    rw [Metric.cauchySeq_iff]
    intro ε hε
    have hl : Tendsto (fun r : ℝ => A*r^2) (𝓝 0) (𝓝 0) := by
      simpa using ((tendsto_id : Tendsto (fun x : ℝ => x) (𝓝 0) (𝓝 0)).pow 2).const_mul A
    obtain ⟨δ,hδ,hd⟩ := Metric.eventually_nhds_iff.mp
      (hl.eventually (gt_mem_nhds (sq_pos_of_pos hε)))
    obtain ⟨k,hk⟩ := Metric.cauchySeq_iff.mp ht.cauchySeq δ hδ
    refine ⟨k,fun m hm n hn => ?_⟩
    have h₀ : dist (‖f m-f n‖) 0 < δ := by
      rw [Real.dist_eq,sub_zero,abs_of_nonneg (norm_nonneg _),← dist_eq_norm]
      exact hk m hm n hn
    rw [dist_eq_norm]
    exact lt_of_pow_lt_pow_left₀ 2 hε.le
      ((D.hess_diff he (hq m) (hq n)).trans_lt (hd h₀))
  obtain ⟨v,hv⟩ := cauchySeq_tendsto_of_complete hc
  refine ⟨v,?_⟩
  have hp := (D.cont_pair.comp B.inc.adjoint.continuous).continuousAt.tendsto.comp ht
  exact (smoothGraph T).isClosed_topologicalClosure.mem_of_tendsto (hp.prodMk_nhds hv)
    (Eventually.of_forall hq)

-- claim: I6-t5-3@1
/-- Closedness and density of the load space yield a strong lift for every square-integrable load. -/
theorem complete_range (he : Elliptic D) (hd : Dense (D.loads : Set (Lp ℝ 2 (baseVol T))))
    (x : Lp ℝ 2 (baseVol T)) : B.inc.adjoint x ∈ D.strong := by
  have hm := hd x
  rw [(D.loads_closed he).closure_eq] at hm
  exact hm

theorem mode_strong (he : Elliptic D) (hd : Dense (D.loads : Set (Lp ℝ 2 (baseVol T))))
    (i : ℕ) : B.mode i ∈ D.strong := by
  have hm := D.complete_range he hd (B.e i • B.basis i)
  rw [map_smul,solve_mode,smul_smul,mul_inv_cancel₀ (B.e_pos i).ne',one_smul] at hm
  exact hm

#print axioms complete_range
#print axioms mode_strong

end Form

end NonLocalLib.Application.I6.Graded.Fifth
