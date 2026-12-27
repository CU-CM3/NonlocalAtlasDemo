module

public import NonLocalLib.Application.P10StateMaterial
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Weighted volume including the vanishing quadratic contribution
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.P10.Periodic.State
open MeasureTheory Filter Topology Set Metric
open scoped ENNReal NNReal RealInnerProductSpace

variable {d : ℕ} {Y : Type*} [AddCommGroup Y] [MetricSpace Y] [IsTopologicalAddGroup Y]
  [SecondCountableTopology Y] [MeasurableSpace Y] [BorelSpace Y] [CompactSpace Y]
  {Ω : Set (V d)}

variable (D : Medium d Y) (S : Scales Ω Y)
scoped instance negVolume (d : ℕ) : (volume : Measure (V d)).IsNegInvariant := by
  constructor
  unfold Measure.neg
  have h := Measure.map_addHaar_smul (volume : Measure (V d)) (show (-1 : ℝ) ≠ 0 by norm_num)
  simpa [abs_inv, abs_pow] using h


namespace Medium

def m₀ (x : V d) := D.long.quadratic.weight Ω x

def smallVolume (n : ℕ) (x : V d) :=
  ∫ t in Ω, shortKernel D.localBond.quadratic D.β S n x t

def mε (n : ℕ) (x : V d) := D.m₀ (Ω := Ω) x + (S.e n)^2 * D.smallVolume S n x

omit [SecondCountableTopology Y] [MeasurableSpace Y] [BorelSpace Y]
    [CompactSpace Y] [IsTopologicalAddGroup Y] in
theorem volume_nonneg (n : ℕ) (x : V d) : 0 ≤ D.smallVolume S n x := by
  apply integral_nonneg
  intro t
  have h := S.positive n
  exact mul_nonneg (mul_nonneg (by positivity)
    (D.localBond.quadratic_nonneg _)) (D.contrast_pos _).le

omit [SecondCountableTopology Y] [MeasurableSpace Y] [BorelSpace Y]
    [IsTopologicalAddGroup Y] in
theorem smallVolume_le (n : ℕ) (x : V d) :
    ‖D.smallVolume S n x‖ ≤ cap D.localBond.quadratic D.β :=
  (norm_integral_le_integral_norm _).trans ((shortBound D.localBond.quadratic D.β S n).row x).2

omit [SecondCountableTopology Y] [MeasurableSpace Y] [BorelSpace Y]
    [IsTopologicalAddGroup Y] in
theorem volume_limit (x : V d) :
    Tendsto (fun n => D.mε S n x) atTop (𝓝 (D.m₀ (Ω := Ω) x)) := by
  have h : Tendsto (fun n => (S.e n)^2 * D.smallVolume S n x) atTop (𝓝 0) := by
    apply squeeze_zero_norm (fun n => (norm_mul _ _).le.trans
      (mul_le_mul_of_nonneg_left (D.smallVolume_le S n x) (norm_nonneg _)))
    simpa using ((S.vanish.pow 2).norm.mul_const (cap D.localBond.quadratic D.β))
  simpa only [add_zero,mε] using h.const_add (D.m₀ (Ω := Ω) x)

omit [SecondCountableTopology Y] [MeasurableSpace Y] [BorelSpace Y]
    [IsTopologicalAddGroup Y] in
theorem volume_meas (n : ℕ) : Measurable (D.mε S n) :=
  D.long.quadratic.weight_continuous Ω |>.measurable.add (measurable_const.mul
    (shortBound D.localBond.quadratic D.β S n).measurable.stronglyMeasurable.integral_prod_right'.measurable)

omit [SecondCountableTopology Y] [MeasurableSpace Y] [BorelSpace Y]
    [CompactSpace Y] [IsTopologicalAddGroup Y] in
theorem volume_floor [NeZero d] : ∃ a : ℝ, 0 < a ∧ ∀ x ∈ Ω,
    a ≤ D.m₀ (Ω := Ω) x ∧ ∀ n, a ≤ D.mε S n x := by
  obtain ⟨a,ha,hl⟩ := D.long.weight_lower S.openSet S.bounded
  exact ⟨a,ha,fun x hx => ⟨hl x hx,fun n => (hl x hx).trans
    (le_add_of_nonneg_right (mul_nonneg (sq_nonneg _) (D.volume_nonneg S n x)))⟩⟩

def inverseVolume [NeZero d] : Multiplier (volume : Measure (V d)) S := by
  let h := D.volume_floor S
  let a := h.choose
  have ha : 0 < a := h.choose_spec.1
  have hl := h.choose_spec.2
  refine {
    a := fun n x => (D.mε S n x)⁻¹
    b := fun x => ContinuousMap.const Y (D.m₀ (Ω := Ω) x)⁻¹
    am := fun n => (D.volume_meas S n).inv.stronglyMeasurable
    bm := ?_
    cap := a⁻¹
    pos := by positivity
    bound := ?_
    regular := ?_
    error := ?_
  }
  · have hc : Continuous (ContinuousMap.const Y : ℝ → C(Y,ℝ)) :=
      ContinuousMap.continuous_of_continuous_uncurry _ continuous_fst
    exact hc.comp_stronglyMeasurable
      (D.long.quadratic.weight_continuous Ω).measurable.inv.stronglyMeasurable
  · intro n
    filter_upwards [ae_restrict_mem S.openSet.measurableSet] with x hx
    have hi := (hl x hx).2 n
    rw [Real.norm_of_nonneg (inv_nonneg.mpr (ha.le.trans hi))]
    simpa only [one_div] using one_div_le_one_div_of_le ha hi
  · filter_upwards [ae_restrict_mem S.openSet.measurableSet] with x hx
    have hi := (hl x hx).1
    apply (ContinuousMap.norm_le _ (inv_nonneg.mpr ha.le)).mpr
    intro y
    rw [ContinuousMap.const_apply,Real.norm_of_nonneg (inv_nonneg.mpr (ha.le.trans hi))]
    simpa only [one_div] using one_div_le_one_div_of_le ha hi
  · filter_upwards [ae_restrict_mem S.openSet.measurableSet] with x hx
    exact tendsto_sub_nhds_zero_iff.mpr
      ((D.volume_limit S x).inv₀ (ha.trans_le (hl x hx).1).ne')

end Medium

end NonLocalLib.Application.P10.Periodic.State
