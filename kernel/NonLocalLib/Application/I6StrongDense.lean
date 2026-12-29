module
public import NonLocalLib.Application.I6DomainCriterion
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# I6 · Density in the energy norm without density of the loads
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

/-- The closure in the energy norm does not require an H² regularity
hypothesis. The approximants below are compactly supported test fields. -/
theorem strong_dense (ha : 1 ≤ A) : Dense (D.strong : Set F) := by
  intro v
  have hz : D.pair v ∈ zeroSpace T := by rw [← D.domain]; exact ⟨v,rfl⟩
  rw [Metric.mem_closure_iff]
  intro ε hε
  have hc : Continuous (fun y : PairSpace T => 2*A*‖D.pair v - y‖^2) :=
    continuous_const.mul ((continuous_const.sub continuous_id).norm.pow 2)
  have h₀ : 2*A*‖D.pair v - D.pair v‖^2 < ε^2 := by simpa using sq_pos_of_pos hε
  have hu : ∀ᶠ y : PairSpace T in 𝓝 (D.pair v), 2*A*‖D.pair v-y‖^2 < ε^2 :=
    hc.continuousAt.eventually (gt_mem_nhds h₀)
  change D.pair v ∈ closure (smoothPair T '' {f : Field d | tsupport f.u ⊆ interior (body T)}) at hz
  obtain ⟨_,hy,w,hw,rfl⟩ := mem_closure_iff_nhds.mp hz _ hu
  obtain ⟨u,hq,hb,hg⟩ := D.smooth_strong w (subset_closure ⟨w,hw,rfl⟩)
  have he : D.pair u = smoothPair T w := Prod.ext hb hg
  refine ⟨u,hq,?_⟩
  rw [dist_eq_norm]
  apply lt_of_pow_lt_pow_left₀ 2 hε.le
  apply (D.compare ha v u).trans_lt
  rwa [he]

#print axioms strong_dense

end Form

end NonLocalLib.Application.I6.Graded.Fifth
