module

public import NonLocalLib.Application.P10StateLocalLimit
public import NonLocalLib.Application.P10StateDensity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Short-range operator convergence on both conjugate exponents
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.P10.Periodic.State
open MeasureTheory Filter Topology Set Metric
open scoped ENNReal NNReal RealInnerProductSpace

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
    [MeasurableSpace X] [BorelSpace X] {m : Measure X} [m.IsAddHaarMeasure] [m.IsNegInvariant]
    {Y : Type*} [AddCommGroup Y] [MetricSpace Y] [IsTopologicalAddGroup Y]
    [SecondCountableTopology Y] [MeasurableSpace Y] [BorelSpace Y]
    [CompactSpace Y] {ν : Measure Y} [IsProbabilityMeasure ν] [ν.IsAddLeftInvariant]
    {Ω : Set X} [IsFiniteMeasure (m.restrict Ω)] {ε : ℕ → ℝ}
    {p : ℝ≥0∞} [Fact (1 ≤ p)]

local notation "μ" => m.restrict Ω

variable {q : ℝ≥0∞} [Fact (1 ≤ q)] [p.HolderConjugate q]
  {S : Scales Ω Y}

variable (b : Bond m) (c : C(Y × Y,ℝ)) (S : Scales Ω Y)


omit [NormedSpace ℝ X] [FiniteDimensional ℝ X] [m.IsAddHaarMeasure] [m.IsNegInvariant]
    [SecondCountableTopology Y] [MeasurableSpace Y] [BorelSpace Y]
    [IsFiniteMeasure (m.restrict Ω)] in
theorem cell_cap (v : C(Y,ℝ)) :
    ‖cellValue b c S v‖ ≤ cap b c * ‖v‖ := by
  apply (cell_le b c S v).trans
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  unfold cap
  linarith [norm_nonneg c]

def shortLoss (g : C(Y,ℝ)) : Multiplier m S where
  a n := kernel μ (shortKernel b c S n) (oscillator S (fun _ => g) n)
  b _ := cellValue b c S g
  am n := ((shortBound b c S n).measurable.stronglyMeasurable.mul
    ((osc_cont S (fun _ => g) continuous_const n).stronglyMeasurable.comp_measurable
      measurable_snd)).integral_prod_right'
  bm := stronglyMeasurable_const
  cap := cap b c * ‖g‖
  pos := mul_nonneg (shortBound b c S 0).positive.le (norm_nonneg _)
  bound n := Eventually.of_forall (row_bound' (shortBound b c S n)
    (osc_cont S (fun _ => g) continuous_const n).measurable
    (fun _ => g.norm_coe_le_norm _))
  regular := Eventually.of_forall fun _ => cell_cap b c S g
  error := by
    filter_upwards [ae_restrict_mem S.openSet.measurableSet] with x hx
    exact local_limit b c S (fun _ => g) continuous_const (fun _ => le_rfl) x hx

omit [MeasurableSpace Y] [BorelSpace Y] in
theorem continuous_short (hp : p ≠ ∞) (u : BoundedContinuousFunction X C(Y,ℝ)) :
    let v := BoundedContinuousFunction.toLp p μ ℝ u
    Tendsto (fun n => (shortBound b c S n).op hp (reconstruct μ S.P (S.e n) v) -
      reconstruct μ S.P (S.e n) ((shortFibre b c S μ).applyLp v)) atTop (𝓝 0) := by
  intro v
  let w := (shortFibre b c S μ).applyLp v
  let r := fun n => reconstruct μ S.P (S.e n) (p := p)
  let k := fun n => shortKernel b c S n
  let d := fun n => (shortBound b c S n).op hp (r n v) - r n w
  have hv : ⇑v =ᵐ[μ] ⇑u := BoundedContinuousFunction.coeFn_toLp _ _ _ _
  have he (n) : ⇑(d n) =ᵐ[μ] fun x => kernel μ (k n) (oscillator S u n) x -
      cellValue b c S (u x) (S.P.phase (S.e n) x) := by
    have heq : ⇑(r n v) =ᵐ[μ] oscillator S u n := by
      apply (reconstruct_coe μ S.P (S.e n) v).trans
      exact hv.mono fun x hx => congrArg (fun a : C(Y,ℝ) => a (S.P.phase (S.e n) x)) hx
    have h₁ := ((shortBound b c S n).op_apply hp (r n v)).trans
      (kernel_congr (k := k n) heq).eventuallyEq
    filter_upwards [Lp.coeFn_sub ((shortBound b c S n).op hp (r n v)) (r n w),
      h₁,reconstruct_coe μ S.P (S.e n) w,(shortFibre b c S μ).coe v,hv]
      with x hs ha hr hw hu
    change w x = _ at hw
    change r n w x = _ at hr
    dsimp only [d]
    rw [hs,Pi.sub_apply,ha,hr,hw,hu]
    rfl
  have hpos := (shortBound b c S 0).positive
  apply dominated (U := d) hp (memLp_const (cap b c * ‖u‖ + cap b c * ‖u‖))
  · intro n
    filter_upwards [he n] with x hx
    rw [hx]
    apply (norm_sub_le _ _).trans
    apply add_le_add (row_bound' (shortBound b c S n) (osc_cont S u u.continuous n).measurable
      (fun x => ((u x).norm_coe_le_norm _).trans (u.norm_coe_le_norm x)) x)
    exact ((cellValue b c S (u x)).norm_coe_le_norm _).trans
      ((cell_cap b c S (u x)).trans (mul_le_mul_of_nonneg_left (u.norm_coe_le_norm x) hpos.le))
  · filter_upwards [ae_all_iff.mpr he,ae_restrict_mem S.openSet.measurableSet] with x hx hΩ
    exact (local_limit b c S u u.continuous u.norm_coe_le_norm x hΩ).congr'
      (Eventually.of_forall fun n => (hx n).symm)

variable (ν : Measure Y) [IsProbabilityMeasure ν] [ν.IsAddLeftInvariant]

def shortAction (hp : p ≠ ∞) : Consistent (S.bridge m ν hp) where
  micro n := (shortBound b c S n).op hp
  regular := (shortFibre b c S μ).applyLp
  uniform := ⟨cap b c,fun n => (shortBound b c S n).op_norm hp⟩
  strong := (S.bridge m ν hp).dense_test
    (BoundedContinuousFunction.toLp_denseRange C(Y,ℝ) μ ℝ hp)
    (fun n => (shortBound b c S n).op hp) (shortFibre b c S μ).applyLp
    (fun n => (shortBound b c S n).op_norm hp) (continuous_short b c S hp)

def shortEntry (hp : p ≠ ∞) (hq : q ≠ ∞) : Entry (S.pairing m ν hp hq) where
  direct := shortAction b c S ν hp
  dual := shortAction b.reverse (flipWeight c) S ν hq
  adjoint n u z := by
    refine (TimeFilter.transpose_pair (shortBound b c S n) hp hq u z).trans ?_
    apply congrArg (pair μ p q u)
    apply Lp.ext
    refine ((TimeFilter.transpose (shortBound b c S n)).op_apply hq z).trans ?_
    refine EventuallyEq.trans ?_ ((shortBound b.reverse (flipWeight c) S n).op_apply hq z).symm
    exact Eventually.of_forall fun x => integral_congr_ae (Eventually.of_forall fun t =>
      congrArg (· * z t) (short_flip b c S n t x))

end NonLocalLib.Application.P10.Periodic.State
