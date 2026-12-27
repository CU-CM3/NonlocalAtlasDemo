module

public import NonLocalLib.Application.E6CylinderShift
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The spacetime weak identity and energy control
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

/-- Weak equation for arbitrary square-integrable tests having a compact
C¹ trace in time. The state is continued by its initial value to t ≤ 0.
The usual positive-time tests are a subset of these tests. -/
def Equation (T : H →L[ℝ] Base ν) (c : ℝ) (u : ℝ≥0 → bounded ν)
    (W : Curve H) : Prop :=
  ∀ (P : ℝ → H) (p q : ℝ → Base ν), MemLp P 2 volume →
    (∀ t, T (P t) = p t) → HasCompactSupport p →
    (∀ t, HasDerivAt p (q t) t) → Continuous q →
    (∫ t : ℝ, ⟪data (u t.toNNReal),q t⟫) = c * ∫ t, ⟪W t,P t⟫

theorem Scheme.difference (S : Scheme T hm c J Z) (hh : 0 < h) (f : bounded ν)
    (P : H) (t : ℝ) :
    h⁻¹ * ⟪data (gridAt J h f (t-h))-data (gridAt J h f t),T P⟫ =
      c * ⟪fieldAt J Z h f t,P⟫ := by
  rcases lt_or_ge 0 t with ht|ht
  · rw [← neg_sub,inner_neg_left]
    unfold gridAt fieldAt
    rw [index_shift hh ht,series,Function.iterate_succ_apply',S.eqn h hh,neg_mul,neg_neg]
    field_simp
  simp only [gridAt,fieldAt,index_zero hh ht,index_zero hh (sub_nonpos.mpr (ht.trans hh.le)),
    sub_self,series,inner_zero_left,mul_zero]

theorem Scheme.passage (S : Scheme T hm c J Z) (hU : Limit J U)
    (f : bounded ν) (hp : ∀ n, 0 < d n) (hd : Tendsto d atTop (𝓝 0))
    (hv : Converges (fun n => fieldAt J Z (d n) f) W) :
    Equation T c (fun t => U t f) W := by
  intro P p q hP he hk hq hc
  obtain ⟨B,hB,hf⟩ := E6StepMoment.bound f
  let v := fun n t => data (gridAt J (d n) f t)
  have hv₁ (n : ℕ) : StronglyMeasurable (v n) :=
    samples (hp n) (fun j => data ((J (d n))^[j] f))
  have hv₂ (n : ℕ) (t : ℝ) : ‖v n t‖ ≤ size ν B :=
    bounded_data hB.le (S.toCompare.cap (hp n) f hB.le hf _)
  have ht := test_limit hv₁ hv₂ (u := fun t : ℝ => data (U t.toNNReal f))
    (S.grid_strong hU hp hd f one_pos) hp hd hq hc hk
  apply tendsto_nhds_unique ht
  refine ((hv P hP).const_mul c).congr' (Eventually.of_forall fun n => ?_)
  rw [← integral_const_mul]
  apply integral_congr_ae
  apply Eventually.of_forall
  intro t
  simp only [← he]
  exact (S.difference (hp n) f (P t) t).symm

structure Evolution (T : H →L[ℝ] Base ν) (hm : 0 < m) (c : ℝ)
    (f : bounded ν) (u : ℝ≥0 → bounded ν) (W : Curve H) : Prop where
  start : u 0 = f
  continuous : Continuous fun t => (u t).val
  bound : ∀ B ≥ 0, Cap ν f.val B → ∀ t, Cap ν (u t).val B
  energy : c*‖W‖^2 ≤ storage ν m f.val
  trace : ∀ᵐ t ∂volume.restrict (Ioi (0:ℝ)), T (W t) = state hm (u t.toNNReal)
  equation : Equation T c u W

theorem Scheme.solve [CompleteSpace H] [TopologicalSpace.SeparableSpace H]
    (S : Scheme T hm c J Z) :
    ∃ (U : ℝ≥0 → bounded ν → bounded ν) (V : bounded ν → Curve H),
      Limit J U ∧ (∀ f, Evolution T hm c f (fun t => U t f) (V f)) ∧
      ∀ t f g, directed (U t f).val (U t g).val ≤ directed f.val g.val := by
  obtain ⟨U,hU⟩ := S.toCompare.construct S.approx
  choose d V hp hd hb hv using S.extract
  refine ⟨U,V,hU,fun f => ?_,S.toCompare.order_limit hU⟩
  exact ⟨hU.start f,S.toCompare.time S.approx hU f,
    fun _ hB hf => S.toCompare.bound_time hU hB hf,hb f,
    S.identify hU f (hp f) (hd f) (hv f),S.passage hU f (hp f) (hd f) (hv f)⟩

#print axioms Scheme.solve

end NonLocalLib.Application.E6Cylinder
