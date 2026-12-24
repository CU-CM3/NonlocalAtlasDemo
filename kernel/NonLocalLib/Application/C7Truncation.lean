module

public import NonLocalLib.Application.C7Forms
public import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# C7 · Row cancellation under symmetric truncation

The uncancelled row involving only u(x) can be integrated after a
positive-distance cut. In contrast, the mixed form is integrable as
it stands by the comparison estimates. The difference on each cut
is odd under the exchange of the two variables.
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.C7Truncation
open MeasureTheory Set Filter Topology NonLocalLib.Application.C7Graph NonLocalLib.Application.C7Comparison
open NonLocalLib.Application.C7Forms
open scoped RealInnerProductSpace ENNReal

variable {E V : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    [MeasurableSpace V] [BorelSpace V] {d : Data E V} {C D : ℝ}

local notation "ν" => Measure.prod (volume : Measure E) (volume : Measure E)

def band (n : ℕ) : Set (E × E) := {z | 1 / ((n:ℝ)+1) ≤ dist z.1 z.2}

theorem band_measurable (n : ℕ) : MeasurableSet (band n : Set (E × E)) :=
  measurableSet_le measurable_const (measurable_fst.dist measurable_snd)

def point (d : Data E V) (n : ℕ) (z : E × E) (v : V) :=
  (band n).indicator d.a z * ⟪v,d.e z⟫^2

def diag (d : Data E V) (u : d.space) (n : ℕ) (z : E × E) :=
  point d n z (d.state u z.1)

def row (d : Data E V) (n : ℕ) (x : E) (v : V) := ∫ y, point d n (x,y) v

/-- The first three hypotheses hold for the projected vector kernel
and for a scalar increment with e = 1. The last two conditions replace
pointwise cancellation by its version with a common lower bound. -/
structure Cancellation (d : Data E V) : Prop where
  skew : ∀ z, d.a z.swap = -d.a z
  parity : ∀ z, d.e z.swap = d.e z ∨ d.e z.swap = -d.e z
  away : ∀ n, ∃ L : ℝ, 0 ≤ L ∧ ∀ᵐ x ∂volume, x ∈ d.Ω →
    (∫⁻ y, ENNReal.ofReal |(band n).indicator d.a (x,y)|) ≤ ENNReal.ofReal L
  lower : ∃ M : ℝ, 0 ≤ M ∧ ∀ᵐ x ∂volume, x ∈ d.Ω →
    ∀ v : V, ∀ n : ℕ, -(M * ‖v‖^2) ≤ row d n x v
  limit : ∀ᵐ x ∂volume, x ∈ d.Ω → ∀ v : V, ∀ ε : ℝ, 0 < ε →
    ∀ᶠ n in atTop, -ε < row d n x v

theorem integrable_row (h : Comparison d C D) (hc : Cancellation d)
    (u : d.space) (n : ℕ) : Integrable (diag d u n) ν := by
  obtain ⟨L,hL,ha⟩ := hc.away n
  have m₁ := h.ma.indicator (band_measurable n)
  have m₂ := h.me
  have m₃ : Measurable (⇑(d.state u) : E → V) := (Lp.stronglyMeasurable _).measurable
  have md : Measurable (diag d u n) := by unfold diag point; fun_prop
  have hi := (memLp_two_iff_integrable_sq_norm
    (Lp.memLp (d.state u)).aestronglyMeasurable).mp (Lp.memLp _)
  have hj : (∫⁻ x, ENNReal.ofReal (‖d.state u x‖^2)) < ∞ :=
    (hasFiniteIntegral_iff_ofReal (Eventually.of_forall (fun _ => sq_nonneg _))).mp
      hi.hasFiniteIntegral
  refine ⟨md.aestronglyMeasurable, ?_⟩
  unfold HasFiniteIntegral
  rw [lintegral_prod _ md.eNorm.aemeasurable]
  refine lt_of_le_of_lt ?_ (ENNReal.mul_lt_top ENNReal.ofReal_lt_top
    (b := ∫⁻ x, ENNReal.ofReal (‖d.state u x‖^2)) hj (a := ENNReal.ofReal L))
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  apply lintegral_mono_ae
  filter_upwards [ha,d.outside u] with x hx ho
  by_cases hΩ : x ∈ d.Ω
  · refine le_trans ?_ (mul_le_mul_left (hx hΩ) _)
    rw [← lintegral_mul_const' _ _ ENNReal.ofReal_ne_top]
    refine lintegral_mono fun y => ?_
    rw [diag,point, Real.eNorm_eq_ofReal_abs, abs_mul,abs_of_nonneg (sq_nonneg ⟪d.state u x,d.e (x,y)⟫),
      ← ENNReal.ofReal_mul (abs_nonneg _)]
    refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left ?_ (abs_nonneg _))
    rw [sq_le_sq, abs_of_nonneg (norm_nonneg _)]
    exact (abs_real_inner_le_norm _ _).trans (mul_le_of_le_one_right (norm_nonneg _) (h.unit _))
  simp [diag,point,ho hΩ]

theorem integrable_skew (h : Comparison d C D) (u : d.space) :
    Integrable (skew d (d.state u) (d.state u)) ν :=
  (L2.integrable_inner (𝕜 := ℝ) (line h u) (projection h (d.state u))).congr (skew_eq h u u)

omit [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] in
private theorem odd (hc : Cancellation d) (u : d.space) (n : ℕ) (z : E × E) :
    diag d u n z.swap - (band n).indicator (skew d (d.state u) (d.state u)) z.swap =
      -(diag d u n z - (band n).indicator (skew d (d.state u) (d.state u)) z) := by
  have he : z.swap ∈ band n ↔ z ∈ band n := by simp [band, dist_comm z.1 z.2]
  by_cases hz : z ∈ band n
  · rcases hc.parity z with ha|ha <;>
      simp only [diag,point, indicator_of_mem hz, indicator_of_mem (he.mpr hz),skew,
        Data.inc,hc.skew,ha,Prod.fst_swap, Prod.snd_swap,inner_neg_right,inner_sub_left] <;> ring
  simp [diag,point,he,hz]

theorem integral_row (h : Comparison d C D) (hc : Cancellation d)
    (u : d.space) (n : ℕ) :
    (∫ x, row d n x (d.state u x)) =
      ∫ z, (band n).indicator (skew d (d.state u) (d.state u)) z ∂ν := by
  have hi := integrable_row h hc u n
  have hj := (integrable_skew h u).indicator (band_measurable n)
  change (∫ x, ∫ y, diag d u n (x,y)) = _
  rw [← integral_prod _ hi]
  let G := (band n).indicator (skew d (d.state u) (d.state u))
  let F (z : E × E) := diag d u n z - G z
  have hzero : (∫ z, F z ∂ν) = -(∫ z, F z ∂ν) := by
    rw [← integral_neg]
    exact (integral_prod_swap F (μ := volume) («ν» := volume)).symm.trans
      (integral_congr_ae (Eventually.of_forall (odd hc u n)))
  unfold F G at hzero
  rw [integral_sub hi hj] at hzero
  linarith

theorem limit_integral (h : Comparison d C D) (hc : Cancellation d) (u : d.space) :
    Tendsto (fun n => ∫ x, row d n x (d.state u x)) atTop
      (𝓝 ⟪line h u,projection h (d.state u)⟫) := by
  let G := skew d (d.state u) (d.state u)
  have hi : Integrable G ν := integrable_skew h u
  simp_rw [integral_row h hc u,L2.inner_def,integral_congr_ae (skew_eq h u u)]
  apply tendsto_integral_of_dominated_convergence (fun z => ‖G z‖)
    (fun n => (hi.indicator (band_measurable n)).aestronglyMeasurable) hi.norm
  · intro n
    exact Eventually.of_forall fun z => norm_indicator_le_norm_self _ z
  filter_upwards with z
  by_cases he : z.1 = z.2
  · simp [band, indicator, G, skew, Data.inc, he]
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [tendsto_one_div_add_atTop_nhds_zero_nat.eventually
    (ge_mem_nhds (dist_pos.mpr he))] with n hn
  exact (indicator_of_mem (show z ∈ band n from hn) G).symm

end NonLocalLib.Application.C7Truncation
