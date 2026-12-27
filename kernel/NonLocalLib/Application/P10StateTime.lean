module

public import NonLocalLib.Application.P10StateDual
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Two-scale spatial tests with arbitrary Lᵠ time dependence
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.P10.Periodic.State
open MeasureTheory Filter Topology Set Metric
open scoped ENNReal NNReal RealInnerProductSpace

variable {V U Z : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup U] [NormedSpace ℝ U] [NormedAddCommGroup Z] [NormedSpace ℝ Z]

variable {V' U' Z' : Type*} [NormedAddCommGroup V'] [NormedSpace ℝ V']
  [NormedAddCommGroup U'] [NormedSpace ℝ U'] [NormedAddCommGroup Z'] [NormedSpace ℝ Z']

variable {R : Bridge U V Z} {T : Bridge U' V' Z'} {D : Pairing R T}
  {δ : Measure ℝ} {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)] [p.HolderConjugate q]


omit [NormedSpace ℝ V] in
theorem dominated_time {a : ℕ → Lp V q δ} {b : ℝ → ℝ} (hq : q ≠ ∞)
    (hb : MemLp b q δ) (h : ∀ n, ∀ᵐ t ∂δ, ‖a n t‖ ≤ b t)
    (ht : ∀ᵐ t ∂δ, Tendsto (fun n => a n t) atTop (𝓝 0)) :
    Tendsto a atTop (𝓝 0) := by
  let f := fun n => (Lp.memLp (a n)).norm.toLp _
  have he (n) : ⇑(f n) =ᵐ[δ] fun t => ‖a n t‖ := MemLp.coeFn_toLp _
  have hl : Tendsto f atTop (𝓝 0) := by
    apply dominated hq hb
    · intro n
      filter_upwards [he n,h n] with t hx hy
      simpa only [hx,norm_norm] using hy
    · filter_upwards [ae_all_iff.mpr he,ht] with t hx ht'
      exact (show Tendsto (fun n => ‖a n t‖) atTop (𝓝 0) by
        simpa only [norm_zero] using ht'.norm).congr' (Eventually.of_forall fun n => (hx n).symm)
  refine squeeze_zero_norm (fun n => Lp.norm_le_norm_of_ae_le ?_)
    (show Tendsto (fun n => ‖f n‖) atTop (𝓝 0) by simpa only [norm_zero] using hl.norm)
  filter_upwards [he n] with t ht'
  simp [ht']

theorem Consistent.time_strong (A : Consistent R) (hq : q ≠ ∞)
    (z : Lp U q δ) : Tendsto (fun n => (A.micro n).compLpL q δ ((R.sample n).compLpL q δ z) -
      (R.sample n).compLpL q δ (A.regular.compLpL q δ z)) atTop (𝓝 0) := by
  obtain ⟨c,hc⟩ := A.uniform
  let d := fun n => (A.micro n).compLpL q δ ((R.sample n).compLpL q δ z) -
    (R.sample n).compLpL q δ (A.regular.compLpL q δ z)
  have he (n) : ⇑(d n) =ᵐ[δ] fun t =>
      A.micro n (R.sample n (z t)) - R.sample n (A.regular (z t)) := by
    filter_upwards [Lp.coeFn_sub ((A.micro n).compLpL q δ ((R.sample n).compLpL q δ z))
      ((R.sample n).compLpL q δ (A.regular.compLpL q δ z)),
      (A.micro n).coeFn_compLpL ((R.sample n).compLpL q δ z),
      (R.sample n).coeFn_compLpL z,(R.sample n).coeFn_compLpL (A.regular.compLpL q δ z),
      A.regular.coeFn_compLpL z] with t hx ha hb hf hg
    dsimp only [d]
    rw [hx,Pi.sub_apply,ha,hb,hf,hg]
  apply dominated_time (a := d) hq ((Lp.memLp z).norm.const_smul (c + ‖A.regular‖))
  · intro n
    filter_upwards [he n] with t ht
    rw [ht,Pi.smul_apply,smul_eq_mul,add_mul]
    apply (norm_sub_le _ _).trans
    exact add_le_add (((A.micro n).le_of_opNorm_le (hc n) _).trans
      (mul_le_mul_of_nonneg_left (R.le n _) ((norm_nonneg _).trans (hc n))))
        ((R.le n _).trans (A.regular.le_opNorm _))
  · filter_upwards [ae_all_iff.mpr he] with t ht
    exact (A.strong (z t)).congr' (Eventually.of_forall fun n => (ht n).symm)

/-- A slow test can be viewed as a test constant in the periodic variable. -/
def HasLift (T : Bridge U' V' Z') : Prop :=
  ∃ L : V' →L[ℝ] U', ∀ n v, T.sample n (L v) = v

/-- Definition 2.5 in iterated Bochner notation. Time is *not* sampled. -/
def InTime (D : Pairing R T) (q : ℝ≥0∞) [Fact (1 ≤ q)] [p.HolderConjugate q]
    (a : ℕ → Lp V p δ) (u : Lp Z p δ) : Prop :=
  ∀ z : Lp U' q δ, Tendsto
    (fun n => D.bulk.lpPairing δ p q (a n) ((T.sample n).compLpL q δ z)) atTop
      (𝓝 (D.limit.lpPairing δ p q u z))

theorem inTime_iff {a : ℕ → Lp V p δ} {u : Lp Z p δ} : InTime D q a u ↔
    ∀ z : Lp U' q δ, Tendsto (fun n => ∫ t, D.bulk (a n t) (T.sample n (z t)) ∂δ)
      atTop (𝓝 (∫ t, D.limit (u t) (z t) ∂δ)) := by
  unfold InTime
  simp_rw [ContinuousLinearMap.lpPairing_eq_integral]
  have he (z : Lp U' q δ) (n : ℕ) :
      (∫ t, D.bulk (a n t) ((T.sample n).compLpL q δ z t) ∂δ) =
        ∫ t, D.bulk (a n t) (T.sample n (z t)) ∂δ := by
    apply integral_congr_ae
    filter_upwards [(T.sample n).coeFn_compLpL z] with t ht
    rw [ht]
  simp_rw [he]

end NonLocalLib.Application.P10.Periodic.State
