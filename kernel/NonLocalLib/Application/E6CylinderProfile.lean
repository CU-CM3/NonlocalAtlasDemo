module

public import NonLocalLib.Application.E6CylinderIdentify
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The nonlinear trace at positive times
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.E6Cylinder
open MeasureTheory Filter Topology Set Metric
open scoped ENNReal NNReal RealInnerProductSpace ContDiff

open E6Mild (Resolver)
open E6StepMoment NonLocalLib.Kernel ContractiveExtension ImplicitFlow
open E6Continue.Clock (mu mu_pos)
open E6EulerContinuity (Limit)

variable {X H : Type*} [MeasurableSpace X] {ν : Measure X}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {T : H →L[ℝ] Base ν} {J : Resolver ν} {Z : ℝ → bounded ν → H}
    {U : ℝ≥0 → bounded ν → bounded ν} {m h c B : ℝ} {hm : 0 < m}

variable [IsFiniteMeasure ν] {d : ℕ → ℝ} {W : Curve H}

theorem Scheme.grid_strong (S : Scheme T hm c J Z) (hU : Limit J U)
    (hp : ∀ n, 0 < d n) (hd : Tendsto d atTop (𝓝 0))
    (f : bounded ν) {r : ℝ} (hr : 0 < r) (t : ℝ) :
    Tendsto (fun n => state hr (gridAt J (d n) f t)) atTop (𝓝 (state hr (U t.toNNReal f))) := by
  obtain ⟨B,hB,hf⟩ := E6StepMoment.bound f
  exact strong (F := fun n => gridAt J (d n) f t) hr
    (fun n => S.toCompare.cap (hp n) f hB.le hf _) (S.toCompare.mesh S.approx hU (cell_mesh hp hd t) f)

omit [IsFiniteMeasure ν] in
theorem Compare.bound_time (hJ : Compare J) (hU : Limit J U)
    {f : bounded ν} (hB : 0 ≤ B) (hf : Cap ν f.val B) (t : ℝ≥0) : Cap ν (U t f).val B := by
  rcases (show 0 ≤ t from bot_le).eq_or_lt with ht|ht
  · subst t
    rwa [hU.start]
  apply E6StepIteration.closed (hU.endpt t ht f)
  exact Eventually.of_forall fun n => hJ.cap (E6EulerGrid.width_pos ht n) f hB hf (n+1)

theorem Scheme.continuous_state (S : Scheme T hm c J Z) (hU : Limit J U)
    (f : bounded ν) {r : ℝ} (hr : 0 < r) :
    Continuous fun t : ℝ => state hr (U t.toNNReal f) := by
  have ht := (S.toCompare.time S.approx hU f).comp continuous_real_toNNReal
  apply continuous_iff_seqContinuous.mpr
  intro g x hx
  obtain ⟨B,hB,hf⟩ := E6StepMoment.bound f
  exact strong (F := fun i => U (g i).toNNReal f) hr
    (fun _ => S.toCompare.bound_time hU hB.le hf _) ((ht.tendsto x).comp hx)

theorem Scheme.trace_grid (S : Scheme T hm c J Z) (hh : 0 < h)
    (f : bounded ν) {t : ℝ} (ht : 0 < t) :
    T (fieldAt J Z h f t) = state hm (gridAt J h f t) := by
  unfold fieldAt gridAt
  rw [index_shift hh ht,series,Function.iterate_succ_apply']
  exact S.trace h hh _

theorem Scheme.identify [CompleteSpace H] (S : Scheme T hm c J Z) (hU : Limit J U)
    (f : bounded ν) (hp : ∀ n, 0 < d n) (hd : Tendsto d atTop (𝓝 0))
    (hv : Converges (fun n => fieldAt J Z (d n) f) W) :
    ∀ᵐ t ∂volume.restrict (Ioi (0:ℝ)), T (W t) = state hm (U t.toNNReal f) := by
  obtain ⟨B,hB,hf⟩ := E6StepMoment.bound f
  have he : Ioi (0:ℝ) = ⋃ k : ℕ, Ioc (0:ℝ) k := by
    ext t
    simp only [mem_Ioi,mem_iUnion,mem_Ioc]
    constructor
    · intro ht
      obtain ⟨k,hk⟩ := exists_nat_ge t
      exact ⟨k,ht,hk⟩
    · rintro ⟨_,ht,_⟩
      exact ht
  rw [he,ae_restrict_iUnion_iff]
  intro k
  apply hv.image T measurableSet_Ioc (fun n => samples (hp n) _)
    (S.continuous_state hU f hm) (M := size ν (B^m))
  · intro n t ht
    rw [S.trace_grid (hp n) f ht.1]
    exact bounded_state hm hB.le (S.toCompare.cap (hp n) f hB.le hf _)
  intro t ht
  have ht' := S.grid_strong hU hp hd f hm t
  exact ht'.congr' (Eventually.of_forall fun n => (S.trace_grid (hp n) f ht.1).symm)

#print axioms Scheme.identify

end NonLocalLib.Application.E6Cylinder
