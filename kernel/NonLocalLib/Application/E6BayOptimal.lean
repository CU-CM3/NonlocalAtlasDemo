module

public import NonLocalLib.Application.E6ChamberResults
public import NonLocalLib.Application.E6ContinueCost
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Harmonic lifts at individual time levels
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

structure Optimal (T : H →L[ℝ] Base ν) (p : Base ν) (P : H) : Prop where
  trace : T P = p
  harmonic : ∀ q : H, T q = 0 → ⟪P,q⟫ = 0

omit [IsFiniteMeasure ν] in
theorem Optimal.unique {p : Base ν} (hP : Optimal T p P) (hG : Optimal T p G) : P = G := by
  have hz : T (P-G) = 0 := by rw [map_sub,hP.trace,hG.trace,sub_self]
  have h : ‖P-G‖^2 = 0 := by
    rw [← real_inner_self_eq_norm_sq,inner_sub_left,hP.harmonic _ hz,hG.harmonic _ hz,sub_self]
  exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp h))

theorem optimal_step (S : Scheme T hm c J Z) (hh : 0 < h) (f : bounded ν) :
    Optimal T (state hm (J h f)) (Z h f) := by
  refine ⟨S.trace h hh f,fun q hq => ?_⟩
  have hx := S.eqn h hh f q
  rw [hq,inner_zero_right] at hx
  exact (mul_eq_zero.mp hx.symm).resolve_left (neg_ne_zero.mpr (mul_pos hh S.positive).ne')

omit [IsFiniteMeasure ν] in
theorem optimal_limit [CompleteSpace H] [TopologicalSpace.SeparableSpace H]
    {G : ℕ → H} {p : ℕ → Base ν} {w : Base ν}
    (ho : ∀ n, Optimal T (p n) (G n))
    (hp : Tendsto p atTop (𝓝 w)) (hG : Tendsto (fun n => ‖G n‖^2) atTop (𝓝 B)) :
    ∃ P : H, Optimal T w P ∧ ‖P‖^2 ≤ B := by
  obtain ⟨C,hC⟩ := hG.sqrt.bddAbove_range
  have hc (n : ℕ) : ‖G n‖ ≤ C := by
    rw [← Real.sqrt_sq (norm_nonneg (G n))]
    exact hC (Set.mem_range_self n)
  obtain ⟨P,i,hi,_,ht⟩ := Trajectory.weak_subsequence G hc
  refine ⟨P,⟨?_,?_⟩,?_⟩
  · apply ext_inner_right ℝ
    intro y
    have h := ht (T.adjoint y)
    simp only [ContinuousLinearMap.adjoint_inner_right,(ho _).trace] at h
    exact tendsto_nhds_unique h ((hp.comp hi.tendsto_atTop).inner tendsto_const_nhds)
  · intro q hq
    exact tendsto_nhds_unique (ht q) (tendsto_const_nhds.congr'
      (Eventually.of_forall fun n => ((ho (i n)).harmonic q hq).symm))
  have hl := ((hG.comp hi.tendsto_atTop).add_const (‖P‖^2)).sub ((ht P).const_mul 2)
  have he : 0 ≤ B + ‖P‖^2 - 2 * ⟪P,P⟫ := by
    apply ge_of_tendsto hl
    refine Eventually.of_forall fun n => ?_
    change 0 ≤ ‖G (i n)‖^2 + ‖P‖^2 - 2 * ⟪G (i n),P⟫
    rw [add_sub_right_comm,← norm_sub_sq_real]
    exact sq_nonneg _
  rw [real_inner_self_eq_norm_sq] at he
  linarith only [he]

end NonLocalLib.Application.E6Cylinder.Trajectories.Dirichlet
