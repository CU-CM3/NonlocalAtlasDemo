module

public import NonLocalLib.Application.P10ContinueRows
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Action of a kernel with uniformly integrable rows and columns
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.P10.Periodic
open MeasureTheory Filter Set Topology
open scoped ENNReal

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
    [MeasurableSpace X] [BorelSpace X] {m : Measure X} [m.IsAddHaarMeasure]
    {Y : Type*} [AddCommGroup Y] [MetricSpace Y] [IsTopologicalAddGroup Y]
    [SecondCountableTopology Y] [MeasurableSpace Y] [BorelSpace Y]
    [CompactSpace Y] {ν : Measure Y} [IsProbabilityMeasure ν] [ν.IsAddLeftInvariant]
    {ε : ℕ → ℝ}
variable {S : Type*} [MeasurableSpace S] {μ : Measure S}
    {p : ℝ≥0∞} [Fact (1 ≤ p)] {C : ℝ} {k : S → S → ℝ}

theorem index_pos (p : ℝ≥0∞) [Fact (1 ≤ p)] : 0 < p :=
  zero_lt_one.trans_le (Fact.out : (1:ℝ≥0∞) ≤ p)

theorem norm_power {V : Type*} [NormedAddCommGroup V] (hp : p ≠ ∞) (u : Lp V p μ) :
    ‖u‖ ^ p.toReal = ∫ x, ‖u x‖ ^ p.toReal ∂μ := by
  have hr := ENNReal.toReal_pos (index_pos p).ne' hp
  rw [Lp.norm_def, (Lp.memLp u).eLpNorm_eq_integral_rpow_norm (index_pos p).ne' hp,
    ENNReal.toReal_ofReal (by positivity), ← Real.rpow_mul (by positivity),
    inv_mul_cancel₀ hr.ne', Real.rpow_one]

variable [IsFiniteMeasure μ]

theorem Bound.envelope_lp (h : Bound μ k C) (hp : p ≠ ∞) {u : S → ℝ}
    (hm : StronglyMeasurable u) (hu : MemLp u p μ) (hn : ∀ x, 0 ≤ u x) :
    (∀ᵐ x ∂μ, Integrable (fun y => |k x y| * u y) μ) ∧
    MemLp (envelope μ k u) p μ ∧
    (∫ x, ‖envelope μ k u x‖ ^ p.toReal ∂μ) ≤
      C^p.toReal * ∫ y, ‖u y‖ ^ p.toReal ∂μ := by
  let q := p.toReal
  have hq : 1 ≤ q := by
    simpa only [ENNReal.toReal_one] using ENNReal.toReal_mono hp (Fact.out : 1 ≤ p)
  have hv : Integrable (fun y => u y ^ q) μ := by
    simpa only [Real.norm_of_nonneg (hn _)] using hu.integrable_norm_rpow (index_pos p).ne' hp
  have hi := h.major hm (hu.integrable (Fact.out : 1 ≤ p)) hn
  have hj := h.major (hm.measurable.pow_const q).stronglyMeasurable hv
    (fun x => Real.rpow_nonneg (hn x) q)
  have he : StronglyMeasurable (envelope μ k u) :=
    (h.measurable.stronglyMeasurable.norm.mul (hm.comp_measurable measurable_snd)).integral_prod_right'
  have hz : ∀ᵐ x ∂μ, ‖envelope μ k u x‖^q ≤
      C^(q-1) * envelope μ k (fun y => u y ^ q) x := by
    filter_upwards [hi.1.prod_right_ae,hj.1.prod_right_ae] with x hx hy
    have h₀ : 0 ≤ envelope μ k u x := integral_nonneg fun y => mul_nonneg (abs_nonneg _) (hn _)
    rw [Real.norm_of_nonneg h₀]
    exact row_bound (h.measurable.comp (measurable_const.prodMk measurable_id)).norm
      (fun y => abs_nonneg (k x y)) (h.row x).1 (h.row x).2 hn hx hy hq
  have hg : Integrable (fun x => C^(q-1) * envelope μ k (fun y => u y ^ q) x) μ :=
    hj.1.integral_prod_left.const_mul _
  have hm' : Integrable (fun x => ‖envelope μ k u x‖ ^ q) μ := by
    apply hg.mono' (he.measurable.norm.pow_const _).aestronglyMeasurable
    filter_upwards [hz] with x hx
    rwa [Real.norm_of_nonneg (by positivity)]
  refine ⟨hi.1.prod_right_ae, (integrable_norm_rpow_iff he.aestronglyMeasurable
    (index_pos p).ne' hp).mp hm', (integral_mono_ae hm' hg hz).trans ?_⟩
  rw [integral_const_mul]
  have hc := h.positive
  apply (mul_le_mul_of_nonneg_left hj.2
    (show 0 ≤ C^(q-1) by positivity)).trans_eq
  simp_rw [Real.norm_of_nonneg (hn _)]
  rw [←mul_assoc, ← Real.rpow_add_one hc.ne',sub_add_cancel]

theorem Bound.integral_lp (h : Bound μ k C) (hp : p ≠ ∞) (u : Lp ℝ p μ) :
    (∀ᵐ x ∂μ, Integrable (fun y => k x y * u y) μ) ∧
    MemLp (kernel μ k u) p μ ∧
    (∫ x, ‖kernel μ k u x‖ ^ p.toReal ∂μ) ≤ C^p.toReal * ∫ y, ‖u y‖ ^ p.toReal ∂μ := by
  have hm := Lp.stronglyMeasurable u
  have hi := h.envelope_lp hp hm.norm (Lp.memLp u).norm (fun _ => norm_nonneg _)
  have hg : StronglyMeasurable (fun z : S × S => k z.1 z.2 * u z.2) :=
    h.measurable.stronglyMeasurable.mul (hm.comp_measurable measurable_snd)
  have hx : ∀ᵐ x ∂μ, Integrable (fun y => k x y * u y) μ := by
    filter_upwards [hi.1] with x hix
    apply hix.mono' (hg.comp_measurable (measurable_const.prodMk measurable_id)).aestronglyMeasurable
    exact Eventually.of_forall fun y => (norm_mul (k x y) (u y)).le
  have hd (x) : ‖kernel μ k u x‖ ≤ envelope μ k (fun y => ‖u y‖) x := by
    unfold kernel envelope
    apply (norm_integral_le_integral_norm _).trans_eq
    simp_rw [norm_mul,Real.norm_eq_abs]
  have he := hi.2.1.mono' hg.integral_prod_right'.aestronglyMeasurable (Eventually.of_forall hd)
  refine ⟨hx,he,?_⟩
  apply (integral_mono (he.integrable_norm_rpow (index_pos p).ne' hp)
    (hi.2.1.integrable_norm_rpow (index_pos p).ne' hp) (fun x =>
      Real.rpow_le_rpow (norm_nonneg _) ((hd x).trans (le_abs_self _)) ENNReal.toReal_nonneg)).trans
  simpa only [norm_norm] using hi.2.2

end NonLocalLib.Application.P10.Periodic
