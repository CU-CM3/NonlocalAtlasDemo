module

public import NonLocalLib.Application.I6FifthOrdinary
public import NonLocalLib.Application.I6FifthLpSup
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The pointwise maximum of H¹ functions and its boundary trace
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
variable {τ : Measure (Plane d)} [IsFiniteMeasure τ]
    {G : Type*} [NormedAddCommGroup G] [InnerProductSpace ℝ G] [CompleteSpace G]
namespace Ordinary
variable (O : Ordinary T τ G)

theorem join_smooth (f g : First d) :
    ∃ w : G, O.val w = O.val (O.smooth f) ⊔ O.val (O.smooth g) ∧
      O.trace w = O.trace (O.smooth f) ⊔ O.trace (O.smooth g) ∧
      ‖w‖^2 ≤ ‖O.smooth f‖^2 + ‖O.smooth g‖^2 := by
  let δ (n : ℕ) := (1/2:ℝ)^n
  have hp (n : ℕ) : 0 < δ n := by dsimp [δ]; positivity
  have hd : Tendsto δ atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)
  apply pair_limit O.val O.trace O.injective (u := fun n => O.smooth (f.join g (hp n)))
    (fun n => O.bounded f g (hp n)) tendsto_const_nhds
  · apply rounded_limit _ _ hd hp
    intro n
    rw [O.value_smooth,O.value_smooth,O.value_smooth]
    filter_upwards [read_ae T (f.join g (hp n)).cont,read_ae T f.cont,read_ae T g.cont]
      with x hw hf hg
    rw [hw,hf,hg]
    rfl
  apply rounded_limit _ _ hd hp
  intro n
  filter_upwards [O.trace_smooth (f.join g (hp n)),O.trace_smooth f,O.trace_smooth g]
    with x hw hf hg
  rw [hw,hf,hg]
  rfl

omit [IsFiniteMeasure τ] [CompleteSpace G] in
theorem approx (u : G) : ∃ f : ℕ → First d, Tendsto (fun n => O.smooth (f n)) atTop (𝓝 u) := by
  obtain ⟨z,hz,ht⟩ := mem_closure_iff_seq_limit.mp (O.dense u)
  choose f hf using hz
  exact ⟨f,by simpa only [hf] using ht⟩

-- claim: I6-t5-10@1
/-- The pointwise maximum lifts to the energy space, commutes with the trace and satisfies a quadratic norm bound. -/
theorem join_exists (u v : G) :
    ∃ w : G, O.val w = O.val u ⊔ O.val v ∧ O.trace w = O.trace u ⊔ O.trace v ∧
      ‖w‖^2 ≤ ‖u‖^2 + ‖v‖^2 := by
  obtain ⟨f,hf⟩ := O.approx u
  obtain ⟨g,hg⟩ := O.approx v
  choose w hw ht hb using fun n => O.join_smooth (f n) (g n)
  apply pair_limit O.val O.trace O.injective hb ((hf.norm.pow 2).add (hg.norm.pow 2))
  · simp_rw [hw]
    exact continuous_sup.continuousAt.tendsto.comp
      ((O.val.continuous.continuousAt.tendsto.comp hf).prodMk_nhds
        (O.val.continuous.continuousAt.tendsto.comp hg))
  simp_rw [ht]
  exact continuous_sup.continuousAt.tendsto.comp
    ((O.trace.continuous.continuousAt.tendsto.comp hf).prodMk_nhds
      (O.trace.continuous.continuousAt.tendsto.comp hg))

theorem meet_exists (u v : G) :
    ∃ w : G, O.val w = O.val u ⊓ O.val v ∧ O.trace w = O.trace u ⊓ O.trace v ∧
      ‖w‖^2 ≤ ‖u‖^2 + ‖v‖^2 := by
  obtain ⟨w,hw,ht,hb⟩ := O.join_exists (-u) (-v)
  refine ⟨-w,?_,?_,?_⟩
  · rw [map_neg,hw,map_neg,map_neg,neg_sup,neg_neg,neg_neg]
  · rw [map_neg,ht,map_neg,map_neg,neg_sup,neg_neg,neg_neg]
  simpa only [norm_neg] using hb

#print axioms join_exists
#print axioms meet_exists

end Ordinary

end NonLocalLib.Application.I6.Graded.Fifth
