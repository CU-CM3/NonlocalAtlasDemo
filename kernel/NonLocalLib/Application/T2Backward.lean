module

public import NonLocalLib.Application.T2SpatialTest
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-!
# T2 · Strong time traces and the positive-part estimate

The time derivative is expressed by a left difference quotient in L¹.
Taking a supporting functional of the positive part at the later time
avoids assuming differentiability of a norm or a choice of sign on ties.
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.T2.Flow
open MeasureTheory Set Filter Topology Function Entropy

variable {μ : Measure ℝ} [SFinite μ] {g : ℝ → ℝ → ℝ} {L T a b s t : ℝ}
  {U V : Field} {u v : ℝ → ℝ}

/-- Backward difference minus the divergence term, in spatial variables. -/
def defect (μ : Measure ℝ) (g : ℝ → ℝ → ℝ) (U : Field) (s t x : ℝ) :=
  U s x - U t x - (t-s) * rate μ g (U t) x

/-- Strong L¹ solutions tending to the same constant at spatial infinity
in the sense that each slice differs from it by an integrable function. -/
structure Solution (μ : Measure ℝ) (g : ℝ → ℝ → ℝ) (T a : ℝ) (U : Field) : Prop where
  space : ∀ t ∈ Icc 0 T, Slice (U t) a
  trace : ∀ t ∈ Icc 0 T, Tendsto (fun s => ∫ x, |U s x - U t x|) (𝓝[Icc 0 T] t) (𝓝 0)
  joint : ∀ t ∈ Ioc 0 T, FiniteJump μ g (U t)
  equation : ∀ t ∈ Ioc 0 T, Tendsto
    (fun s => (∫ x, |defect μ g U s t x|) / (t-s)) (𝓝[<] t) (𝓝 0)

def excess (u v : ℝ → ℝ) (x : ℝ) := max (u x - v x) 0
def cost (U V : Field) (t : ℝ) := ∫ x, excess (U t) (V t) x

lemma shift_difference (p : Slice u a) (q : Slice v a) : Integrable (fun x => u x - v x) := by
  simpa only [Pi.sub_def, sub_sub_sub_cancel_right] using p.tail.sub q.tail

lemma pos_int (p : Slice u a) (q : Slice v b) (ab : a ≤ b) :
    Integrable (excess u v) := by
  apply (p.tail.abs.add q.tail.abs).mono'
    (((p.meas.sub q.meas).max measurable_const).aestronglyMeasurable)
  filter_upwards with x
  change ‖max (u x - v x) 0‖ ≤ |u x - a| + |v x - b|
  rw [Real.norm_eq_abs, abs_of_nonneg (le_max_right _ _)]
  exact max_le (by linarith [le_abs_self (u x - a), neg_le_abs (v x - b)])
    (add_nonneg (abs_nonneg _) (abs_nonneg _))

lemma back_error (p : Solution μ g T a U) (hs : s ∈ Icc 0 T) (ht : t ∈ Ioc 0 T) :
    Integrable (defect μ g U s t) :=
  (shift_difference (p.space _ hs) (p.space _ (Ioc_subset_Icc_self ht))).sub
    ((show Integrable (uncurry (jump g (U t))) (μ.prod volume) from p.joint _ ht).integral_prod_right.const_mul (t-s))

lemma real_cost (i j k l : ℝ) :
    |max (i-j) 0 - max (k-l) 0| ≤ |i-k| + |j-l| := by
  have b := add_nonneg (abs_nonneg (i-k)) (abs_nonneg (j-l))
  have u := le_abs_self (i-k)
  have v := neg_le_abs (i-k)
  have w := le_abs_self (j-l)
  have z := neg_le_abs (j-l)
  rw [abs_le]
  constructor
  · rcases le_total (k-l) 0 with e|e
    · rw [max_eq_right e]
      linarith [le_max_right (i-j) (0:ℝ)]
    · rw [max_eq_left e]
      linarith [le_max_left (i-j) (0:ℝ)]
  · rcases le_total (i-j) 0 with e|e
    · rw [max_eq_right e]
      linarith [le_max_right (k-l) (0:ℝ)]
    · rw [max_eq_left e]
      linarith [le_max_left (k-l) (0:ℝ)]

omit [SFinite μ] in
lemma cost_continuous (p : Solution μ g T a U) (q : Solution μ g T b V)
    (ab : a ≤ b) : ContinuousOn (cost U V) (Icc 0 T) := by
  intro t ht
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  have h := (p.trace t ht).add (q.trace t ht)
  rw [zero_add] at h
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h
    (Eventually.of_forall fun _ => norm_nonneg _)
  filter_upwards [self_mem_nhdsWithin] with s hs
  have hi := shift_difference (p.space s hs) (p.space t ht)
  have hj := shift_difference (q.space s hs) (q.space t ht)
  have kp := pos_int (p.space s hs) (q.space s hs) ab
  have kq := pos_int (p.space t ht) (q.space t ht) ab
  unfold cost
  rw [← integral_sub kp kq, ← integral_add hi.abs hj.abs]
  refine (norm_integral_le_integral_norm _).trans ?_
  refine integral_mono (kp.sub kq).norm (hi.abs.add hj.abs) (fun x => ?_)
  rw [Real.norm_eq_abs]
  exact real_cost _ _ _ _

/-- A one-sided estimate on sufficiently short backward intervals extends
to the entire compact interval by maximizing against a strict barrier. -/
lemma backwards {d : ℝ → ℝ} (order : s ≤ t) (hc : ContinuousOn d (Icc s t))
    (h : ∀ r ∈ Ioc s t, ∀ ε : ℝ, 0 < ε →
      ∀ᶠ z in 𝓝[<] r, d r ≤ d z + ε * (r-z)) : d t ≤ d s := by
  by_contra! bad
  have st : s < t := order.lt_of_ne (by rintro rfl; exact (lt_irrefl _ bad))
  let k := (d t - d s) / (t - s)
  have pos : 0 < k := div_pos (sub_pos.mpr bad) (sub_pos.mpr st)
  have eq : k * (t-s) = d t - d s := div_mul_cancel₀ _ (sub_pos.mpr st).ne'
  let w := fun r => d r - k / 2 * r
  have cw : ContinuousOn w (Icc s t) := hc.sub (continuousOn_const.mul continuousOn_id)
  obtain ⟨r, hr, hrw⟩ := isCompact_Icc.exists_isMaxOn ⟨t, order, le_rfl⟩ cw
  have sr : s < r := by
    apply hr.1.lt_of_ne
    intro he
    have e : w t ≤ w r := hrw ⟨order, le_rfl⟩
    unfold w at e
    rw [← he] at e
    linarith
  obtain ⟨z, hz, zr, lim⟩ := ((eventually_mem_set.mpr (Icc_mem_nhdsLT sr)).and
    ((eventually_mem_set.mpr self_mem_nhdsWithin).and (h r ⟨sr, hr.2⟩ (k/4) (by linarith)))).exists
  have m : w z ≤ w r := hrw ⟨hz.1, hz.2.trans hr.2⟩
  unfold w at m
  have zr' : z < r := zr
  linarith [mul_pos pos (sub_pos.mpr zr')]

end NonLocalLib.Application.T2.Flow
