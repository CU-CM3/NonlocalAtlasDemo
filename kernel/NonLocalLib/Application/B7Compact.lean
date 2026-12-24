module

public import NonLocalLib.Application.B7Graph
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
public import Mathlib.Analysis.Normed.Operator.Compact.Basic
import Mathlib.MeasureTheory.Integral.Prod

@[expose] public section
noncomputable section

/-!
# B7 · Recovering an L² function from nearby ball averages

Bound the squared deviation by the energy restricted to the ball.
The averaging scale is r and the largest pair distance is 2r.
-/

namespace NonLocalLib.Application.B7Averages
open MeasureTheory Set Filter Metric Topology NonLocalLib.Application.B7Levels NonLocalLib.Application.B7Graph
open scoped ENNReal

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [Nontrivial E] [MeasurableSpace E] [BorelSpace E]
    {Ω : Set E} {r α δ : ℝ} {x c : E}

local notation "X" => Lp ℝ 2 (volume : Measure E)

def average (u : X) (c : E) (r : ℝ) :=
  (volume.real (ball c r))⁻¹ * ∫ y in ball c r, u y

omit [Nontrivial E] in
theorem on_ball (u : X) (c : E) (r : ℝ) : IntegrableOn (⇑u) (ball c r) := by
  let _ : IsFiniteMeasure (volume.restrict (ball c r)) :=
    isFiniteMeasure_restrict.mpr measure_ball_lt_top.ne
  exact ((Lp.memLp u).mono_measure Measure.restrict_le_self).integrable (by norm_num)

omit [Nontrivial E] in
theorem average_sub (u v : X) (c : E) (r : ℝ) :
    average (u-v) c r = average u c r - average v c r := by
  unfold average
  rw [← mul_sub,← integral_sub (on_ball u c r) (on_ball v c r)]
  exact congrArg _ (integral_congr_ae ((Lp.coeFn_sub u v).filter_mono
    (ae_mono Measure.restrict_le_self)))

omit [Nontrivial E] in
theorem average_bound {u : X} (hu : ‖u‖ ≤ 1) (c : E) (r : ℝ) :
    |average u c r| ≤
      (volume.real (ball (0:E) r))⁻¹ * (volume.real (ball (0:E) r) + 1) := by
  let A := ball c r
  have h₀ : |∫ y in A, u y| ≤ ∫ y in A, 1 + u y^2 := by
    refine (abs_integral_le_integral_abs).trans ?_
    refine integral_mono (on_ball u c r).abs
      ((integrableOn_const measure_ball_lt_top.ne).add (integrable_sq u).integrableOn) ?_
    intro y
    change |u y| ≤ 1 + u y^2
    rcases le_total 0 (u y) with h|h
    · rw [abs_of_nonneg h]; nlinarith [sq_nonneg (u y-1)]
    rw [abs_of_nonpos h]; nlinarith [sq_nonneg (u y+1)]
  have h₁ : (∫ y in A, 1 + u y^2) ≤ volume.real A + 1 := by
    rw [integral_add (integrableOn_const measure_ball_lt_top.ne)
      (integrable_sq u).integrableOn, setIntegral_const, smul_eq_mul,mul_one]
    apply add_le_add_right
    refine (setIntegral_le_integral (integrable_sq u)
      (Eventually.of_forall fun _ => sq_nonneg _)).trans ?_
    change mass (⇑u) volume ≤ 1
    rw [← norm_mass]
    exact pow_le_one₀ (norm_nonneg _) hu
  have hh := mul_le_mul_of_nonneg_left (h₀.trans h₁)
    (inv_nonneg.mpr (measureReal_nonneg (μ := volume) (s := A)))
  rw [average,abs_mul,abs_of_nonneg (inv_nonneg.mpr measureReal_nonneg)]
  unfold A at hh
  simpa only [Measure.addHaar_real_ball_center volume c r] using hh

omit [Nontrivial E] in
private theorem square_on_ball (u : X) (c : E) (r a : ℝ) :
    IntegrableOn (fun y => (a-u y)^2) (ball c r) := by
  let A := ball c r
  have hi : IntegrableOn (fun y => (a-u y)^2) A := by
    refine Integrable.congr (((integrableOn_const (show volume A ≠ ∞ from measure_ball_lt_top.ne)
      (C := a^2)).sub ((on_ball u c r).const_mul (2*a))).add (integrable_sq u).integrableOn) ?_
    filter_upwards with y
    simp only [Pi.add_apply, Pi.sub_apply]
    ring
  exact hi

omit [Nontrivial E] in
private theorem square_avg (u : X) (hr : 0 < r) (a : ℝ)
    (ha : |average u c r| ≤ δ) :
    volume.real (ball c r) * a^2 ≤
      2 * (∫ y in ball c r, (a-u y)^2) + 4 * δ^2 * volume.real (ball c r) := by
  let A := ball c r
  have hA : 0 < volume.real A := ENNReal.toReal_pos
    (measure_ball_pos volume c hr).ne' measure_ball_lt_top.ne
  have hi := square_on_ball u c r a
  have hb : (∫ y in A, 2*a^2) ≤ ∫ y in A, 2*(a-u y)^2 + 4*a*u y := by
    refine integral_mono (integrableOn_const measure_ball_lt_top.ne)
      ((hi.const_mul 2).add ((on_ball u c r).const_mul _)) ?_
    intro y
    nlinarith [sq_nonneg (u y)]
  rw [setIntegral_const, smul_eq_mul, integral_add (hi.const_mul 2)
    ((on_ball u c r).const_mul _), integral_const_mul, integral_const_mul] at hb
  have he : (∫ y in A, u y) = volume.real A * average u c r := by
    rw [average, ← mul_assoc,mul_inv_cancel₀ hA.ne',one_mul]
  rw [he] at hb
  have hδ : average u c r ^ 2 ≤ δ^2 := sq_le_sq.mpr (ha.trans (le_abs_self _))
  have h' := mul_nonneg hA.le (sq_nonneg (a - 2*average u c r))
  have h'' := mul_le_mul_of_nonneg_left hδ hA.le
  unfold A at *
  nlinarith only [hb,h',h'']

omit [Nontrivial E] in
private theorem bound (u : X) (hα : 0 < α) (hr : 0 < r)
    (hx : x ∈ ball c r) (ha : |average u c r| ≤ δ) :
    ENNReal.ofReal (volume.real (ball (0:E) r) * (u x)^2) ≤
      ENNReal.ofReal (2 * (2*r)^((Module.finrank ℝ E:ℝ)+α)) *
        (∫⁻ y, ENNReal.ofReal (density α u x y)) +
        ENNReal.ofReal (4*δ^2*volume.real (ball (0:E) r)) := by
  have H := square_avg u hr (u x) ha
  rw [Measure.addHaar_real_ball_center volume c r] at H
  refine (ENNReal.ofReal_le_ofReal H).trans ?_
  rw [ENNReal.ofReal_add (mul_nonneg (by norm_num) (integral_nonneg (fun _ => sq_nonneg _)))
    (by positivity), ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 2),
    ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 2),mul_assoc]
  apply add_le_add_left
  rw [mul_assoc]
  apply mul_le_mul_right
  rw [ofReal_integral_eq_lintegral_ofReal (square_on_ball u c r _) (Eventually.of_forall
    fun _ => sq_nonneg _)]
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine le_trans ?_ (setLIntegral_le_lintegral (ball c r) _)
  refine lintegral_mono_ae ?_
  filter_upwards [ae_restrict_mem measurableSet_ball] with y hy
  rcases eq_or_ne x y with e|e
  · simp [e]
  have hd := dist_pos.mpr e
  have hxy : dist x y ≤ 2*r := by
    linarith [dist_triangle_right x y c,mem_ball.mp hx,mem_ball.mp hy]
  rw [density, ← ENNReal.ofReal_mul (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  rw [← mul_div_assoc, le_div_iff₀ (by positivity), mul_comm ((u x-u y)^2)]
  exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow hd.le hxy (by positivity)) (sq_nonneg _)

omit [Nontrivial E] in
theorem estimate (u : X) (hα : 0 < α) (hr : 0 < r) (hΩ : MeasurableSet Ω)
    (hf : volume Ω ≠ ∞) (ho : ∀ᵐ x ∂volume, x ∉ Ω → u x = 0)
    (near : ∀ x ∈ Ω, ∃ c, x ∈ ball c r ∧ |average u c r| ≤ δ) :
    let V := volume.real (ball (0:E) r)
    ENNReal.ofReal (V * ‖u‖^2) ≤
      ENNReal.ofReal (2 * (2*r)^((Module.finrank ℝ E:ℝ)+α)) * fractional α u volume +
        ENNReal.ofReal (4*δ^2*V * volume.real Ω) := by
  intro V
  have hp : 0 ≤ V := measureReal_nonneg
  rw [norm_mass,mass, ENNReal.ofReal_mul hp, ofReal_integral_eq_lintegral_ofReal
    (integrable_sq u) (Eventually.of_forall fun _ => sq_nonneg _),
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    fractional,← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    ENNReal.ofReal_mul (by positivity : 0 ≤ 4*δ^2*V),ofReal_measureReal hf,
    ← lintegral_indicator_const hΩ,← lintegral_add_right _ (measurable_const (a := ENNReal.ofReal (4*δ^2*V)) |>.indicator hΩ)]
  refine lintegral_mono_ae ?_
  filter_upwards [ho] with x hx
  by_cases h : x ∈ Ω
  · obtain ⟨c,hc,ha⟩ := near x h
    rw [indicator_of_mem h,← ENNReal.ofReal_mul hp]
    exact bound u hα hr hc ha
  simp [hx h]

end NonLocalLib.Application.B7Averages

/-!
# B7 · Compactness of the zero-exterior mass embedding

Discretize finitely many ball averages. Two elements of the graph
unit ball with the same discretized data are close in L². The power
r^α makes the approximation uniform for every positive order.
-/

namespace NonLocalLib.Application.B7Compact
open MeasureTheory Set Filter Metric Topology NonLocalLib.Application.B7Levels NonLocalLib.Application.B7Graph
open NonLocalLib.Application.B7Averages
open scoped ENNReal

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [Nontrivial E] [MeasurableSpace E] [BorelSpace E]
    {Ω : Set E} {k a : E × E → ℝ} {α c D q r ε : ℝ}

local notation "X" => Lp ℝ 2 (volume : Measure E)

private theorem choose_radius {V b : ℝ} (n : ℕ) (hc : 0 < c) (hα : 0 < α)
    (hV : 0 < V) (he : 0 < ε) : ∃ r : ℝ, 0 < r ∧
      8 * 2^((n:ℝ)+α)*r^α + 4*r^2*V*b*c < V*c*ε^2 := by
  have H : Tendsto (fun r : ℝ => 8 * 2^((n:ℝ)+α)*r^α + 4*r^2*V*b*c)
      (𝓝[>] 0) (𝓝 0) := by
    have h : ContinuousAt (fun r : ℝ => 8 * 2^((n:ℝ)+α)*r^α + 4*r^2*V*b*c) 0 := by
      have hp : ContinuousAt (fun r : ℝ => r^α) 0 :=
        Real.continuousAt_rpow_const 0 α (Or.inr hα.le)
      exact (continuousAt_const.mul hp).add (by fun_prop)
    simpa [Real.zero_rpow hα.ne'] using
      (h.tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi 0)))
  obtain ⟨r,h,hr⟩ := ((H.eventually (gt_mem_nhds (show (0:ℝ) < V*c*ε^2 by positivity))).and eventually_mem_nhdsWithin).exists
  exact ⟨r,hr,h⟩

private theorem close (hΩ : MeasurableSet Ω) (h : Bounds Ω k a α c D q)
    (he : 0 < ε) (hr : 0 < r)
    (hs : let V := volume.real (ball (0:E) 1)
          8 * 2^((Module.finrank ℝ E:ℝ)+α)*r^α + 4*r^2*V*volume.real Ω*c < V*c*ε^2)
    (u : (model Ω k a).space) (hu : ‖u‖ ≤ 2)
    (near : ∀ x ∈ Ω, ∃ y, x ∈ ball y r ∧
      |average ((model Ω k a).state u) y r| ≤ r) :
    ‖(model Ω k a).state u‖ < ε := by
  let d := model Ω k a
  let f := d.state u
  let n := Module.finrank ℝ E
  let V := volume.real (ball (0:E) 1)
  let B := volume.real (ball (0:E) r)
  let A := 2*(2*r)^((n:ℝ)+α)
  have hc := h.pos
  have ha : 0 ≤ A := by unfold A; positivity
  have hm : 0 ≤ B := measureReal_nonneg
  have hv : 0 < V := ENNReal.toReal_pos (measure_ball_pos volume _ one_pos).ne'
    measure_ball_lt_top.ne
  have hB : B = r^n * V := by
    unfold B V n
    rw [← Measure.addHaar_real_closedBall_eq_addHaar_real_ball,
      Measure.addHaar_real_closedBall volume _ hr.le]
  have hA : A = 2 * 2^((n:ℝ)+α) * r^n * r^α := by
    unfold A
    rw [Real.mul_rpow (by norm_num) hr.le,Real.rpow_add hr,Real.rpow_natCast]
    ring
  have hg : ENNReal.ofReal c * fractional α f volume ≤ ENNReal.ofReal (4:ℝ) := by
    refine (h.fractional_bound u).trans (ENNReal.ofReal_le_ofReal ?_)
    exact (pow_le_pow_left₀ (norm_nonneg _) ((field_le u).trans hu) 2).trans_eq (by norm_num)
  have H : c * (B*‖f‖^2) ≤ A*4 + c*(4*r^2*B*volume.real Ω) := by
    rw [← ENNReal.ofReal_le_ofReal_iff (by positivity),ENNReal.ofReal_mul hc.le,
      ENNReal.ofReal_add (by positivity) (by positivity),ENNReal.ofReal_mul ha,
      ENNReal.ofReal_mul hc.le]
    refine (mul_le_mul_right (estimate f h.order hr hΩ h.finite (d.outside u) near) _).trans ?_
    rw [mul_add,mul_left_comm]
    exact add_le_add (mul_le_mul_right hg _) le_rfl
  have H' : V*c*‖f‖^2 ≤ 8 * 2^((n:ℝ)+α)*r^α + 4*r^2*V*volume.real Ω*c := by
    apply le_of_mul_le_mul_left _ (show 0 < r^n by positivity)
    rw [hB,hA] at H
    linarith only [H]
  have hlt : ‖f‖^2 < ε^2 := lt_of_mul_lt_mul_left (H'.trans_lt hs) (mul_pos hv hc).le
  exact lt_of_not_ge (fun hh => hlt.not_ge (pow_le_pow_left₀ he.le hh _))

theorem compact (hΩ : MeasurableSet Ω) (hb : Bornology.IsBounded Ω)
    (h : Bounds Ω k a α c D q) : IsCompactOperator (model Ω k a).state := by
  classical
  let d := model Ω k a
  let S := d.state '' closedBall (0:d.space) 1
  apply (isCompactOperator_iff_isCompact_closure_image_closedBall d.state.toLinearMap zero_lt_one).mpr
  rw [isCompact_iff_totallyBounded_isComplete]
  refine ⟨TotallyBounded.closure ?_,isClosed_closure.isComplete⟩
  change TotallyBounded S
  apply Metric.totallyBounded_of_finite_discretization
  intro ε he
  have hv : 0 < volume.real (ball (0:E) 1) :=
    ENNReal.toReal_pos (measure_ball_pos volume _ one_pos).ne' measure_ball_lt_top.ne
  obtain ⟨r,hr,hs⟩ := choose_radius (b := volume.real Ω) (Module.finrank ℝ E)
    h.pos h.order hv he
  obtain ⟨T,hT,ht⟩ := Metric.totallyBounded_iff.mp
    (hb.isCompact_closure.totallyBounded.subset subset_closure) r hr
  let _ := hT.fintype
  let L := (volume.real (ball (0:E) r))⁻¹ * (volume.real (ball (0:E) r) + 1)
  obtain ⟨P,hP,hp⟩ := Metric.totallyBounded_iff.mp
    (isCompact_closedBall (0:ℝ) L).totallyBounded (r/2) (_root_.half_pos hr)
  let _ := hP.fintype
  have data (f : S) (x : T) : ∃ y : P, average f.val x.val r ∈ ball y.val (r/2) := by
    have h₁ : ‖f.val‖ ≤ 1 := by
      obtain ⟨u,hu,he⟩ := f.property
      rw [← he]
      rw [mem_closedBall,dist_zero_right] at hu
      exact (state_le u).trans hu
    have hx : average f.val x.val r ∈ closedBall (0:ℝ) L := by
      rw [mem_closedBall,dist_zero_right,Real.norm_eq_abs]
      exact average_bound h₁ x.val r
    obtain ⟨y,hy,H⟩ := mem_iUnion₂.mp (hp hx)
    exact ⟨⟨y,hy⟩,H⟩
  choose G hG using data
  refine ⟨T → P,inferInstance,G,?_⟩
  intro f g heq
  obtain ⟨u,hu,heu⟩ := f.property
  obtain ⟨v,hv,hev⟩ := g.property
  rw [mem_closedBall,dist_zero_right] at hu hv
  have hn : ‖u-v‖ ≤ 2 := (norm_sub_le u v).trans (by linarith)
  rw [dist_eq_norm,← heu,← hev,← map_sub]
  refine close hΩ h he hr hs (u-v) hn ?_
  intro x hx
  obtain ⟨y,hy,hxy⟩ := mem_iUnion₂.mp (ht hx)
  let z : T := ⟨y,hy⟩
  refine ⟨y,hxy,?_⟩
  rw [map_sub,B7Averages.average_sub,heu,hev,← Real.dist_eq]
  have e := hG f z
  rw [heq] at e
  exact (dist_triangle_right _ _ (G g z).val).trans
    ((add_le_add (mem_ball.mp e).le (mem_ball.mp (hG g z)).le).trans_eq (add_halves r))

end NonLocalLib.Application.B7Compact

/-!
# B7 · Exterior liftings and the two orientations of a bond

The datum needs only the local V-energy on Ω × ℝᵈ. Extend its
weighted gradient to both orientations of incident pairs. The
squared norm increases by at most a factor of two.
-/

namespace NonLocalLib.Application.B7Exterior
open MeasureTheory Set Filter Topology NonLocalLib.Application.B7Levels NonLocalLib.Application.B7Cancellation
open NonLocalLib.Application.C7Graph NonLocalLib.Application.C7Comparison NonLocalLib.Application.C7Forms NonLocalLib.Application.C7Lifting
open NonLocalLib.Application.B7Graph
open scoped ENNReal RealInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {Ω : Set E} {k a : E × E → ℝ} {α c D q : ℝ} {g : E → ℝ}

local notation "ν" => Measure.prod (volume : Measure E) (volume : Measure E)
local notation "X" => Lp ℝ 2 (volume : Measure E)
local notation "Y" => Lp ℝ 2 (Measure.prod (volume : Measure E) (volume : Measure E))

def localField (Ω : Set E) (k : E × E → ℝ) (g : E → ℝ) :=
  {z : E × E | z.1 ∈ Ω}.indicator (fun z => Real.sqrt (k z)*(g z.1-g z.2))

def localEnergy (Ω : Set E) (k : E × E → ℝ) (g : E → ℝ) :=
  ∫ z, localField Ω k g z ^ 2 ∂ν

def localMass (Ω : Set E) (g : E → ℝ) := ∫ x in Ω, g x ^ 2

def admissible (Ω : Set E) (k : E × E → ℝ) (g : E → ℝ) :=
  Measurable g ∧ IntegrableOn (fun x => g x^2) Ω ∧
    Integrable (fun z => localField Ω k g z^2) ν

theorem extend (hΩ : MeasurableSet Ω) (h : Bounds Ω k a α c D q) (hg : admissible Ω k g) :
    ∃ p : Y, encoded (model Ω k a) g (p,p) ∧ ‖p‖^2 ≤ 2*localEnergy Ω k g := by
  let d := model Ω k a
  let F := (incident d).indicator (d.grad k g)
  let L := localField Ω k g
  have mk := h.meas_k
  have mg := hg.1
  have m : Measurable F := by
    refine Measurable.indicator ?_ ((measurable_fst hΩ).union (measurable_snd hΩ))
    unfold Data.grad Data.inc d model scalar
    fun_prop
  have he (z : E × E) : F z ^2 ≤ L z ^2 + L z.swap ^2 := by
    by_cases hx : z.1 ∈ Ω
    · have hi : z ∈ incident d := Or.inl hx
      have eq : F z = L z := by
        unfold F L localField
        rw [indicator_of_mem hi,indicator_of_mem (show z ∈ {z : E × E | z.1 ∈ Ω} from hx)]
        simp only [Data.grad,d,model,increment]
      rw [eq]
      exact le_add_of_nonneg_right (sq_nonneg _)
    by_cases hy : z.2 ∈ Ω
    · have hi : z ∈ incident d := Or.inr hy
      have eq : L z.swap = -(F z) := by
        unfold F L localField
        rw [indicator_of_mem hi,indicator_of_mem (show z.swap ∈ {z : E × E | z.1 ∈ Ω} from hy)]
        simp only [Data.grad,d,model,increment,h.sym,Prod.fst_swap,Prod.snd_swap]
        ring
      rw [eq,neg_sq]
      exact le_add_of_nonneg_left (sq_nonneg _)
    have hi : z ∉ incident d := fun hz => hz.elim hx hy
    unfold F
    rw [indicator_of_notMem hi,zero_pow (by decide : 2 ≠ 0)]
    positivity
  have hL : Integrable (fun z => L z^2) ν := hg.2.2
  have hL' : Integrable (fun z => L z.swap^2) ν := hL.swap
  have hi : Integrable (fun z => F z^2) ν := by
    refine Integrable.mono' (hL.add hL') (by fun_prop) ?_
    filter_upwards with z
    rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
    exact he z
  have hp := (memLp_two_iff_integrable_sq m.aestronglyMeasurable).mpr hi
  refine ⟨hp.toLp F,⟨hp.coeFn_toLp,hp.coeFn_toLp⟩,?_⟩
  rw [norm_mass,mass]
  refine le_trans (le_of_eq (integral_congr_ae (hp.coeFn_toLp.mono fun _ he =>
    congrArg (·^2) he))) ?_
  refine (integral_mono hi (hL.add hL') he).trans_eq ?_
  simp only [Pi.add_apply]
  rw [integral_add hL hL', integral_prod_swap (fun z => L z^2), two_mul]
  rfl

theorem restrict_energy (hΩ : MeasurableSet Ω) (h : Bounds Ω k a α c D q)
    (hg : Measurable g) {p : Y × Y} (hp : encoded (model Ω k a) g p) :
    Integrable (fun z => localField Ω k g z^2) ν ∧ localEnergy Ω k g ≤ ‖p.1‖^2 := by
  have hk := h.meas_k
  have hl : Measurable (localField Ω k g) := by
    refine Measurable.indicator ?_ (measurable_fst hΩ)
    fun_prop
  have he : (fun z => localField Ω k g z^2) ≤ᵐ[ν] (fun z => p.1 z^2) := by
    filter_upwards [hp.1] with z hz
    rw [hz]
    by_cases hx : z.1 ∈ Ω
    · have hi : z ∈ incident (model Ω k a) := Or.inl hx
      rw [localField, indicator_of_mem hi,
        indicator_of_mem (show z ∈ {z : E × E | z.1 ∈ Ω} from hx)]
      simp [Data.grad,model,Data.inc,scalar]
    rw [localField,indicator_of_notMem (show z ∉ {z : E × E | z.1 ∈ Ω} from hx),
      zero_pow (by decide : 2 ≠ 0)]
    exact sq_nonneg _
  have hi : Integrable (fun z => localField Ω k g z^2) ν := by
    refine Integrable.mono' (integrable_sq p.1) (by fun_prop) ?_
    filter_upwards [he] with z hz
    rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
    exact hz
  rw [norm_mass]
  exact ⟨hi,integral_mono_ae hi (integrable_sq p.1) he⟩

theorem state_mass (hΩ : MeasurableSet Ω) (hg : admissible Ω k g)
    (u : (model Ω k a).space) :
    let v := ⇑((model Ω k a).state u)
    IntegrableOn (fun x => (g x+v x)^2) Ω ∧
      ‖(model Ω k a).state u‖^2 ≤ 2*localMass Ω g + 2*localMass Ω (fun x => g x+v x) := by
  intro v
  have mg := hg.1
  have mv : Measurable v := (Lp.stronglyMeasurable _).measurable
  have hi : Integrable (fun x => v x^2) := integrable_sq _
  have hj : IntegrableOn (fun x => (g x+v x)^2) Ω := by
    refine Integrable.mono' ((hg.2.1.const_mul 2).add (hi.integrableOn.const_mul 2))
      (by fun_prop) ?_
    filter_upwards with x
    rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
    simp only [Pi.add_apply]
    nlinarith [sq_nonneg (g x-v x)]
  refine ⟨hj,?_⟩
  have he : (∫ x, v x^2) = ∫ x in Ω, v x^2 := by
    rw [← integral_indicator hΩ]
    apply integral_congr_ae
    filter_upwards [(model Ω k a).outside u] with x hx
    by_cases h : x ∈ Ω
    · rw [indicator_of_mem h]
    have hx' : v x = 0 := hx h
    simp [hx',h]
  rw [norm_mass, mass]
  change (∫ x, v x^2) ≤ _
  rw [he,localMass,localMass,← integral_const_mul,← integral_const_mul,
    ← integral_add (hg.2.1.const_mul _) (hj.const_mul _)]
  exact integral_mono hi.integrableOn ((hg.2.1.const_mul 2).add (hj.const_mul 2))
    (fun x => by nlinarith [sq_nonneg (2*g x+v x)])

def equation (Ω : Set E) (k a : E × E → ℝ) (g : E → ℝ) (v : (model Ω k a).space) :=
  let d := model Ω k a
  (1/2:ℝ)*(∫ z, elastic d g (d.state v) z ∂ν) + ∫ z, skew d g (d.state v) z ∂ν

theorem evaluate_eq (h : Bounds Ω k a α c D q) {p : Y × Y}
    (hp : encoded (model Ω k a) g p) (v : (model Ω k a).space) :
    evaluate h.comparison p v = equation Ω k a g v := by
  let d := model Ω k a
  let f := ⇑(d.state v)
  have he : (fun z => ⟪p.1 z,d.field v z⟫) =ᵐ[ν] elastic d g f := by
    filter_upwards [hp.1,d.field_eq v,Measure.quasiMeasurePreserving_fst.ae (d.outside v),
      Measure.quasiMeasurePreserving_snd.ae (d.outside v)] with z hz he hx hy
    rw [hz,he,Real.inner_apply]
    by_cases hmem : z ∈ incident d
    · rw [indicator_of_mem hmem]
      unfold elastic Data.grad
      calc
        _ = (Real.sqrt (d.k z))^2 * d.inc g z * d.inc f z := by unfold f; ring
        _ = _ := by rw [Real.sq_sqrt (show 0 ≤ d.k z from h.nonneg z)]
    rw [indicator_of_notMem hmem,zero_mul]
    have hx' : f z.1 = 0 := hx (fun h => hmem (Or.inl h))
    have hy' : f z.2 = 0 := hy (fun h => hmem (Or.inr h))
    simp [elastic,Data.inc,hx',hy']
  have ha : (fun z => ⟪p.2 z,projection h.comparison (d.state v) z⟫) =ᵐ[ν] skew d g f := by
    filter_upwards [hp.2,projection_ae h.comparison (d.state v),h.comparison.compatible,
      Measure.quasiMeasurePreserving_fst.ae (d.outside v)] with z hz he hc hx
    rw [hz,he,Real.inner_apply]
    by_cases hmem : z ∈ incident d
    · rw [indicator_of_mem hmem]
      unfold skew Data.grad test ratio
      change Real.sqrt (d.t z)*d.inc g z *
        (d.a z / Real.sqrt (d.t z) * ⟪f z.1,d.e z⟫) =
          d.a z * d.inc g z * ⟪f z.1,d.e z⟫
      by_cases h₀ : d.t z = 0
      · have h₁ : d.a z = 0 := hc h₀
        simp [h₀,h₁]
      have hn := Real.sqrt_ne_zero'.mpr
        ((show 0 ≤ d.t z from h.nonneg z).lt_of_ne (Ne.symm h₀))
      field_simp
    rw [indicator_of_notMem hmem,zero_mul]
    have hx' : f z.1 = 0 := hx (fun h => hmem (Or.inl h))
    simp [skew,hx']
  change 1/2 * ⟪p.1,d.field v⟫ + ⟪p.2,projection h.comparison (d.state v)⟫ = _
  rw [L2.inner_def,L2.inner_def,integral_congr_ae he,integral_congr_ae ha]
  rfl

end NonLocalLib.Application.B7Exterior
