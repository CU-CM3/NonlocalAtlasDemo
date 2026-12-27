module

public import NonLocalLib.Application.E6BayDissipate
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Accumulated midpoint cost and positive-time lift bounds
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.E6Cylinder.Trajectories.Dirichlet
open MeasureTheory Filter Topology Set Metric
open Real
open scoped ENNReal NNReal Classical BigOperators

open E6Continue E6Mild E6StepMoment E6EulerGrid E6EulerContinuity
open NonLocalLib.Kernel ImplicitFlow ContractiveExtension
open scoped RealInnerProductSpace
variable {X : Type*} [MeasurableSpace X] {ν : Measure X} [IsFiniteMeasure ν]
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {T : H →L[ℝ] Base ν} {J : Resolver ν} {Z : ℝ → bounded ν → H}
    {U : ℝ≥0 → bounded ν → bounded ν} {m h c B : ℝ} {hm : 0 < m}
    {P G : H} {f u v : bounded ν} {s : ℝ≥0}

theorem cost_on_grid (S : Scheme T hm c J Z) (hh : 0 < h) (hp : T P = state hm f)
    (n : ℕ) :
    ∃ G, Optimal T (state hm ((J h)^[n+1] f)) G ∧ ‖G‖^2 ≤ ‖P‖^2 ∧
      distance ν m ((J h)^[n+1] f).val f.val ≤
        ((n+1:ℕ):ℝ)*h*c*constant m*(‖P‖^2-‖G‖^2) := by
  induction n with
  | zero =>
    refine ⟨_,optimal_step S hh f,(step_drop S hh hp).1,?_⟩
    simpa only [Nat.zero_add,Nat.cast_one,one_mul,Function.iterate_one] using (step_drop S hh hp).2
  | succ n ih =>
    obtain ⟨F,hF,hfp,hd⟩ := ih
    let v := (J h)^[n+1] f
    let r : ℝ := ((n+1:ℕ):ℝ)
    have hr : 0 < r := by unfold r; positivity
    obtain ⟨hg,he⟩ := step_drop S hh hF.trace
    rw [Function.iterate_succ_apply',Nat.cast_succ]
    refine ⟨Z h v,optimal_step S hh v,hg.trans hfp,?_⟩
    apply le_of_mul_le_mul_left _ hr
    refine (triangle_weighted hm (J h v) v f hr).trans ?_
    apply (add_le_add (mul_le_mul_of_nonneg_left hd (by positivity : 0 ≤ r+1))
      (mul_le_mul_of_nonneg_left he (by positivity : 0 ≤ (r+1)*r))).trans_eq
    unfold r v
    ring

theorem grid_limit {F : ℕ → H} (S : Scheme T hm c J Z) (hU : Limit J U)
    (hs : 0 < s)
    (ht : ∀ n, Optimal T (state hm ((J (width s n))^[n+1] f)) (F n))
    (hn : ∀ n, ‖F n‖^2 ≤ B) [CompleteSpace H] [TopologicalSpace.SeparableSpace H] :
    ∃ (P : H) (b : ℝ) (i : ℕ → ℕ), Optimal T (state hm (U s f)) P ∧
      ‖P‖^2 ≤ b ∧ b ≤ B ∧ StrictMono i ∧ Tendsto (fun n => ‖F (i n)‖^2) atTop (𝓝 b) := by
  obtain ⟨b,hb,i,hi,he⟩ := isCompact_Icc.tendsto_subseq (x := fun n => ‖F n‖^2)
    (fun n => ⟨sq_nonneg _,hn n⟩)
  obtain ⟨A,hA,ha⟩ := E6StepMoment.bound f
  have ht' := strong (F := fun n => (J (width s n))^[n+1] f) hm
    (fun n => S.toCompare.cap (width_pos hs n) f hA.le ha _) (hU.endpt s hs f)
  obtain ⟨P,hP,hp⟩ := optimal_limit (G := F ∘ i) (fun n => ht (i n))
    (ht'.comp hi.tendsto_atTop) he
  exact ⟨P,b,i,hP,hp,hb.2,hi,he⟩

theorem after_step (S : Scheme T hm c J Z) (hU : Limit J U)
    (hs : 0 < s) (f : bounded ν) [CompleteSpace H] [TopologicalSpace.SeparableSpace H] :
    ∃ P, Optimal T (state hm (U s f)) P := by
  choose G hG hn using fun n => last_level S (width_pos hs n) f n
  have hb (n : ℕ) : ‖G n‖^2 ≤ storage ν m f.val / ((s:ℝ)*c) := by
    rw [le_div_iff₀ (mul_pos (NNReal.coe_pos.mpr hs) S.positive),mul_comm]
    have h := hn n
    rw [exact_time] at h
    exact (le_add_of_nonneg_right (storage_nn hm _)).trans h
  obtain ⟨P,_,_,hP,_⟩ := grid_limit S hU hs hG hb
  exact ⟨P,hP⟩

end NonLocalLib.Application.E6Cylinder.Trajectories.Dirichlet
