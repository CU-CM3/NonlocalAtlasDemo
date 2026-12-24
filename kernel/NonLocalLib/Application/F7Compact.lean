module

public import NonLocalLib.Application.F7Critical
public import Mathlib.MeasureTheory.Integral.Average
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# F7 · Compactness on bounded extension domains

Di Nezza, Palatucci and Valdinoci, arXiv:1104.4345v3, Corollary 7.2.
We compare each extension to nearby ball averages in L¹. A finite
cover at each small radius and compactness of the countable product
give a common subsequence. Interpolation with Theorem 6.5 then works
for all subcritical exponents, including those below p.
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.F7Compact
open MeasureTheory Filter Topology Metric Set NonLocalLib.Application.F7 NonLocalLib.Application.F7Critical
open scoped ENNReal

variable {p q r s : ℝ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [Nontrivial E] [MeasurableSpace E] [BorelSpace E]
    {μ : Measure E} [μ.IsAddHaarMeasure] {f : E → ℝ}

def avg (μ : Measure E) (f : E → ℝ) (c : E) (r : ℝ) :=
  (μ.real (ball c r))⁻¹ * (∫ x in ball c r, f x ∂μ)

def C (μ : Measure E) (s p : ℝ) :=
  (2:ℝ)^(dim E+s*p) / μ.real (ball (0 : E) 1)

private theorem linear (hp : 1 ≤ p) {r : ℝ} (hr : 0 < r) (a : ℝ) :
    |a| ≤ r + r^(1-p) * |a|^p := by
  rcases le_total |a| r with h|h
  · exact h.trans (le_add_of_nonneg_right (by positivity))
  have h1 : 1 ≤ |a|/r := (one_le_div hr).mpr h
  have h2 := Real.rpow_le_rpow_of_exponent_le h1 hp
  rw [Real.rpow_one, Real.div_rpow (abs_nonneg _) hr.le] at h2
  rw [Real.rpow_sub hr, Real.rpow_one]
  refine le_trans ?_ (le_add_of_nonneg_left hr.le)
  field_simp at h2 ⊢
  exact h2

omit [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [Nontrivial E] [BorelSpace E]
    [μ.IsAddHaarMeasure] in
private theorem norm_eq (hq : 0 < q) (hf : Measurable f) :
    eLpNorm f (ENNReal.ofReal q) μ = lpMoment μ f q ^ (q⁻¹) := by
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (ENNReal.ofReal_pos.mpr hq).ne'
    ENNReal.ofReal_ne_top hf.aestronglyMeasurable, ENNReal.toReal_ofReal hq.le]
  simp only [Real.eNorm_eq_ofReal_abs, lpMoment, one_div]

omit [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [Nontrivial E] [BorelSpace E]
    [μ.IsAddHaarMeasure] in
private theorem mem (hq : 0 < q) (hf : Measurable f) (h : lpMoment μ f q ≠ ∞) :
    MemLp f (ENNReal.ofReal q) μ := by
  apply (memLp_iff_eLpNorm_of_pos (ENNReal.ofReal_pos.mpr hq)).mpr
  rw [norm_eq hq hf]
  exact lt_top_iff_ne_top.mpr (ENNReal.rpow_ne_top_of_nonneg (by positivity) h)

omit [Nontrivial E] [BorelSpace E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [μ.IsAddHaarMeasure] in
private theorem bounded_avg (hp : 1 ≤ p)
    {M : ℝ≥0∞} (hM : M ≠ ∞) (hb : lpMoment μ f p ≤ M)
    (c : E) (hB : μ (ball c r) ≠ ∞) :
    |avg μ f c r| ≤ (μ.real (ball c r))⁻¹ * (μ (ball c r) + M).toReal := by
  have h := eNorm_integral_le_lintegral_eNorm (μ := μ.restrict (ball c r)) f
  have he : (∫⁻ x in ball c r, ‖f x‖ₑ ∂μ) ≤ μ (ball c r) + M := by
    have h' : (∫⁻ x in ball c r, ‖f x‖ₑ ∂μ) ≤
        ∫⁻ x in ball c r, 1 + ENNReal.ofReal |f x| ^ p ∂μ := by
      refine lintegral_mono fun x => ?_
      rw [Real.eNorm_eq_ofReal_abs, ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) (by linarith),
        ← ENNReal.ofReal_one, ← ENNReal.ofReal_add (by norm_num) (by positivity)]
      apply ENNReal.ofReal_le_ofReal
      simpa using linear hp one_pos (f x)
    rw [lintegral_add_left measurable_const, setLIntegral_const, one_mul] at h'
    exact h'.trans (add_le_add le_rfl ((setLIntegral_le_lintegral _ _).trans hb))
  rw [avg, Measure.real, abs_mul, abs_of_nonneg (inv_nonneg.mpr ENNReal.toReal_nonneg)]
  refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr ENNReal.toReal_nonneg)
  rw [Real.eNorm_eq_ofReal_abs] at h
  exact (ENNReal.ofReal_le_iff_le_toReal (ENNReal.add_ne_top.mpr ⟨hB, hM⟩)).mp (h.trans he)

omit [Nontrivial E] [BorelSpace E] in
private theorem C_pos : 0 < C μ s p := by
  let _ := FiniteDimensional.proper ℝ E
  have hv : 0 < μ.real (ball (0 : E) 1) :=
    ENNReal.toReal_pos (measure_ball_pos μ _ one_pos).ne' measure_ball_lt_top.ne
  unfold C
  positivity

private theorem local_linear (hp : 1 ≤ p) (hs : 0 < s) (hr : 0 < r)
    {x c y : E} (hx : x ∈ ball c r) (hy : y ∈ ball c r) :
    ‖f x - f y‖ₑ ≤ ENNReal.ofReal (r^s) + μ (ball c r) *
      (ENNReal.ofReal (r^s) * ENNReal.ofReal (C μ s p)) * row f s p x y := by
  let _ := FiniteDimensional.proper ℝ E
  have hv : 0 < μ.real (ball (0 : E) 1) :=
    ENNReal.toReal_pos (measure_ball_pos μ _ one_pos).ne' measure_ball_lt_top.ne
  have hc : 0 < C μ s p := C_pos
  have hd : 0 < dim E := by unfold dim; exact_mod_cast Module.finrank_pos (R := ℝ) (M := E)
  have hp' := zero_lt_one.trans_le hp
  have hB : μ (ball c r) = ENNReal.ofReal (r ^ dim E * μ.real (ball 0 1)) := by
    rw [ENNReal.ofReal_mul (by positivity), Measure.real,
      ENNReal.ofReal_toReal measure_ball_lt_top.ne, dim, Real.rpow_natCast]
    exact μ.addHaar_ball c hr.le
  have hpow : r^dim E * μ.real (ball 0 1) * (r^s * C μ s p) =
      (r^s)^(1-p) * (2*r)^(dim E + s*p) := by
    unfold C
    rw [Real.mul_rpow (by norm_num) hr.le, ← Real.rpow_mul hr.le,
      Real.rpow_add hr, show s*(1-p) = s-s*p by ring, Real.rpow_sub hr]
    field_simp
  rw [Real.eNorm_eq_ofReal_abs, hB, ← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_mul (by positivity), hpow, row,
    ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_add (by positivity) (by positivity)]
  refine ENNReal.ofReal_le_ofReal ((linear hp (Real.rpow_pos_of_pos hr s) _).trans ?_)
  rw [mul_assoc]
  gcongr
  rcases eq_or_ne x y with h|h
  · simp [h, Real.zero_rpow hp'.ne']
  have hdist := dist_pos.mpr h
  have hlt : dist x y < 2*r := by
    linarith only [dist_triangle_right x y c, mem_ball.mp hx, mem_ball.mp hy]
  rw [mul_div_assoc', le_div_iff₀ (Real.rpow_pos_of_pos hdist _), mul_comm (|f x-f y|^p)]
  exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow hdist.le hlt.le (by positivity))
    (by positivity)

private theorem approximation (hp : 1 ≤ p) (hs : 0 < s) (hr : 0 < r)
    (hf : Measurable f) (hb : lpMoment μ f p ≠ ∞)
    {x c : E} (hx : x ∈ ball c r) :
    ‖f x - avg μ f c r‖ₑ ≤ ENNReal.ofReal (r^s) +
      (ENNReal.ofReal (r^s) * ENNReal.ofReal (C μ s p)) * ∫⁻ y, row f s p x y ∂μ := by
  let _ := FiniteDimensional.proper ℝ E
  let B := ball c r
  have h0 : 0 < μ B := measure_ball_pos μ c hr
  have ht : μ B ≠ ∞ := measure_ball_lt_top.ne
  have hm : 0 < μ.real B := ENNReal.toReal_pos h0.ne' ht
  have hc : IsFiniteMeasure (μ.restrict B) := isFiniteMeasure_restrict.mpr ht
  have hi : Integrable f (μ.restrict B) :=
    ((mem (zero_lt_one.trans_le hp) hf hb).mono_measure Measure.restrict_le_self).integrable
      (ENNReal.one_le_ofReal.mpr hp)
  have he : μ B * ‖f x - avg μ f c r‖ₑ = ‖∫ y in B, f x - f y ∂μ‖ₑ := by
    rw [integral_sub (integrable_const _) hi, setIntegral_const, smul_eq_mul,
      show μ.real B * f x - (∫ y in B, f y ∂μ) = μ.real B * (f x - avg μ f c r) by
        rw [mul_sub, avg, ← mul_assoc, mul_inv_cancel₀ hm.ne', one_mul],
      eNorm_mul, Real.eNorm_eq_ofReal hm.le, Measure.real, ENNReal.ofReal_toReal ht]
  apply (ENNReal.mul_le_mul_iff_right h0.ne' ht).mp
  rw [he]
  refine (eNorm_integral_le_lintegral_eNorm _).trans ?_
  let t := ENNReal.ofReal (r^s) * ENNReal.ofReal (C μ s p)
  have ht' : μ B * t ≠ ∞ := ENNReal.mul_ne_top ht
    (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top)
  have hle : (∫⁻ y in B, ‖f x - f y‖ₑ ∂μ) ≤
      ∫⁻ y in B, ENNReal.ofReal (r^s) + μ B * t * row f s p x y ∂μ :=
    setLIntegral_mono' measurableSet_ball fun _ hy => local_linear hp hs hr hx hy
  rw [lintegral_add_left measurable_const, setLIntegral_const,
    lintegral_const_mul' _ _ ht', mul_comm (ENNReal.ofReal (r^s))] at hle
  rw [mul_add, ← mul_assoc (μ B)]
  exact hle.trans (add_le_add le_rfl (mul_le_mul_right (setLIntegral_le_lintegral _ _) _))

def BoundedData (μ : Measure E) (f : E → ℝ) (s p : ℝ) (M : ℝ≥0∞) :=
  Measurable f ∧ lpMoment μ f p ≤ M ∧ energy μ f s p ≤ M

def localError (μ : Measure E) (f : E → ℝ) (s p r : ℝ) (x : E) :=
  ENNReal.ofReal (r^s) + ENNReal.ofReal (r^s) * ENNReal.ofReal (C μ s p) *
    ∫⁻ y, row f s p x y ∂μ

variable {M : ℝ≥0∞} {Ω : Set E}

omit [Nontrivial E] in
private theorem measurable_error (hf : Measurable f) :
    Measurable (localError μ f s p r) := by
  have h : Measurable (fun z : E × E => row f s p z.1 z.2) := by unfold row; fun_prop
  exact measurable_const.add (measurable_const.mul h.lintegral_prod_right')

omit [FiniteDimensional ℝ E] [Nontrivial E] [BorelSpace E] [μ.IsAddHaarMeasure] in
private theorem total_error (hf : BoundedData μ f s p M) :
    (∫⁻ x in Ω, localError μ f s p r x ∂μ) ≤
      ENNReal.ofReal (r^s) * (μ Ω + ENNReal.ofReal (C μ s p) * M) := by
  unfold localError
  rw [lintegral_add_left measurable_const, setLIntegral_const,
    lintegral_const_mul' _ _ (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top),
    mul_add, ← mul_assoc]
  exact add_le_add le_rfl (mul_le_mul_right ((setLIntegral_le_lintegral _ _).trans hf.2.2) _)

private theorem comparison {g : E → ℝ}
    (hp : 1 ≤ p) (hs : 0 < s) (hr : 0 < r) (hM : M ≠ ∞)
    (hf : BoundedData μ f s p M) (hg : BoundedData μ g s p M)
    (ho : MeasurableSet Ω)
    (near : ∀ x ∈ Ω, ∃ c, x ∈ ball c r ∧ dist (avg μ f c r) (avg μ g c r) ≤ r^s) :
    lpMoment (μ.restrict Ω) (f - g) 1 ≤ ENNReal.ofReal (r^s) *
      (μ Ω + ENNReal.ofReal (C μ s p)*M + μ Ω + (μ Ω + ENNReal.ofReal (C μ s p)*M)) := by
  have hle : lpMoment (μ.restrict Ω) (f - g) 1 ≤ ∫⁻ x in Ω,
      localError μ f s p r x + ENNReal.ofReal (r^s) + localError μ g s p r x ∂μ := by
    refine setLIntegral_mono' ho fun x hx => ?_
    obtain ⟨c, hc, hdist⟩ := near x hx
    let a := avg μ f c r
    let b := avg μ g c r
    have h1 := approximation hp hs hr hf.1 (ne_top_of_le_ne_top hM hf.2.1) hc
    have h2 := approximation hp hs hr hg.1 (ne_top_of_le_ne_top hM hg.2.1) hc
    rw [Pi.sub_apply, ENNReal.rpow_one]
    refine le_trans ?_ (add_le_add (add_le_add h1 (ENNReal.ofReal_le_ofReal hdist)) h2)
    simp only [Real.eNorm_eq_ofReal_abs, ← Real.dist_eq]
    rw [← ENNReal.ofReal_add dist_nonneg dist_nonneg,
      ← ENNReal.ofReal_add (by positivity) dist_nonneg]
    apply ENNReal.ofReal_le_ofReal
    linarith only [dist_triangle (f x) a b, dist_triangle_right (f x) (g x) b]
  rw [lintegral_add_right _ (measurable_error hg.1), lintegral_add_right _ measurable_const,
    setLIntegral_const] at hle
  rw [mul_add, mul_add _ (_ + _) (μ Ω)]
  exact hle.trans (add_le_add (add_le_add (total_error hf) le_rfl) (total_error hg))

variable {U : ℕ → E → ℝ}

private theorem extract (hp : 1 ≤ p) (hs : 0 < s)
    (ho : MeasurableSet Ω) (hΩ : Bornology.IsBounded Ω)
    (hM : M ≠ ∞) (hU : ∀ i, BoundedData μ (U i) s p M) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧
      Tendsto (fun a : ℕ × ℕ => lpMoment (μ.restrict Ω) (U (φ a.1) - U (φ a.2)) 1)
        atTop (𝓝 0) := by
  classical
  let _ := FiniteDimensional.proper ℝ E
  let r := fun k : ℕ => 1 / (k+1 : ℝ)
  have hr (k) : 0 < r k := by unfold r; positivity
  have h0 : Tendsto r atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have htb : TotallyBounded Ω := hΩ.isCompact_closure.totallyBounded.subset subset_closure
  choose T hT hcover using fun k => Metric.totallyBounded_iff.mp htb (r k) (hr k)
  let _ : ∀ k, Fintype (T k) := fun k => (hT k).fintype
  let Z : ℕ → (k : ℕ) → T k → ℝ := fun n k c => avg μ (U n) c (r k)
  let A := fun k => (μ.real (ball 0 (r k)))⁻¹ * (μ (ball 0 (r k)) + M).toReal
  have ha (k) : 0 ≤ A k := by unfold A Measure.real; positivity
  have hZ (n k : ℕ) : Z n k ∈ closedBall (0 : T k → ℝ) (A k) := by
    rw [mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg (ha k)]
    intro c
    rw [Real.norm_eq_abs]
    have h := bounded_avg (r := r k) hp hM (hU n).2.1 c.val measure_ball_lt_top.ne
    unfold Measure.real at h
    rw [μ.addHaar_ball_center c.val (r k)] at h
    exact h
  have hK := isCompact_univ_pi fun k => isCompact_closedBall (0 : T k → ℝ) (A k)
  obtain ⟨z, _, φ, hφ, hz⟩ := hK.tendsto_subseq (x := Z) (fun n k _ => hZ n k)
  refine ⟨φ, hφ, ENNReal.tendsto_nhds_zero.mpr fun ε hε => ?_⟩
  let B := μ Ω + ENNReal.ofReal (C μ s p)*M + μ Ω + (μ Ω + ENNReal.ofReal (C μ s p)*M)
  have hB : B ≠ ∞ := by
    have hΩ' : μ Ω ≠ ∞ := hΩ.measure_lt_top.ne
    have hf : ENNReal.ofReal (C μ s p) * M ≠ ∞ := ENNReal.mul_ne_top ENNReal.ofReal_ne_top hM
    simp [B, hΩ', hf]
  have hl : Tendsto (fun k => ENNReal.ofReal (r k ^ s)) atTop (𝓝 0) := by
    have h := h0.rpow_const (p := s) (Or.inr hs.le)
    rw [Real.zero_rpow hs.ne'] at h
    simpa only [Function.comp_def, ENNReal.ofReal_zero] using
      ENNReal.continuous_ofReal.continuousAt.tendsto.comp h
  have hlim := ENNReal.Tendsto.mul_const hl (Or.inr hB)
  rw [zero_mul] at hlim
  obtain ⟨k, hk⟩ := (ENNReal.tendsto_nhds_zero.mp hlim ε hε).exists
  have hseq := (tendsto_pi_nhds.mp hz k).cauchySeq
  obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp hseq (r k ^ s) (Real.rpow_pos_of_pos (hr k) _)
  refine eventually_atTop.mpr ⟨(N,N), fun a h => ?_⟩
  refine (comparison hp hs (hr k) hM (hU _) (hU _) ho ?_).trans hk
  intro x hx
  obtain ⟨c, hc, hx'⟩ := mem_iUnion₂.mp (hcover k hx)
  refine ⟨c, hx', ?_⟩
  exact (dist_le_pi_dist (Z (φ a.1) k) (Z (φ a.2) k) ⟨c, hc⟩).trans
    (hN a.1 h.1 a.2 h.2).le

private theorem endpoint (hp : 1 ≤ p) (hs : 0 < s) (hsp : s*p < dim E)
    (hr : r = dim E * p / (dim E - s*p)) (hM : M ≠ ∞)
    (hU : ∀ i, BoundedData μ (U i) s p M) (Ω : Set E) :
    ∃ K : ℝ≥0∞, K ≠ ∞ ∧ ∀ i, lpMoment (μ.restrict Ω) (U i) r ≤ K := by
  have hp' := zero_lt_one.trans_le hp
  have hr' : 0 < r := by
    have hn := (mul_pos hs hp').trans hsp
    rw [hr]
    exact div_pos (mul_pos hn hp') (sub_pos.mpr hsp)
  let B := ENNReal.ofReal (constant μ s p r) * M
  have hb : B ≠ ∞ := ENNReal.mul_ne_top ENNReal.ofReal_ne_top hM
  have ht : 0 < p/r := by positivity
  refine ⟨B^(p/r)⁻¹, ENNReal.rpow_ne_top_of_nonneg (by positivity) hb, fun n => ?_⟩
  refine (setLIntegral_le_lintegral _ _).trans ?_
  apply (ENNReal.rpow_le_rpow_iff ht).mp
  rw [ENNReal.rpow_inv_rpow ht.ne']
  have h := critical hs hp' hsp hr (hU n).1 (.inr (ne_top_of_le_ne_top hM (hU n).2.1))
  exact h.trans (mul_le_mul_right (hU n).2.2 _)

omit [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [Nontrivial E]
    [BorelSpace E] [μ.IsAddHaarMeasure] in
private theorem difference {g : E → ℝ} {K : ℝ≥0∞} (hr : 0 < r)
    (hf : Measurable f) (h1 : lpMoment μ f r ≤ K) (h2 : lpMoment μ g r ≤ K) :
    lpMoment μ (f-g) r ≤ ENNReal.ofReal ((2:ℝ)^r) * (K+K) := by
  have h (x : E) : ENNReal.ofReal |(f-g) x| ^ r ≤ ENNReal.ofReal ((2:ℝ)^r) *
      (ENNReal.ofReal |f x| ^ r + ENNReal.ofReal |g x| ^ r) := by
    simp only [Pi.sub_apply, ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hr.le]
    rw [← ENNReal.ofReal_add (by positivity) (by positivity), ← ENNReal.ofReal_mul (by positivity)]
    apply ENNReal.ofReal_le_ofReal
    rcases le_total |f x| |g x| with h|h
    · have hx : |f x-g x| ≤ 2 * |g x| := by linarith only [abs_sub (f x) (g x), h]
      refine (Real.rpow_le_rpow (abs_nonneg _) hx hr.le).trans ?_
      rw [Real.mul_rpow (by norm_num) (abs_nonneg _)]
      exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (by positivity)) (by positivity)
    have hx : |f x-g x| ≤ 2 * |f x| := by linarith only [abs_sub (f x) (g x), h]
    refine (Real.rpow_le_rpow (abs_nonneg _) hx hr.le).trans ?_
    rw [Real.mul_rpow (by norm_num) (abs_nonneg _)]
    exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (by positivity)) (by positivity)
  have hm : Measurable (fun x => ENNReal.ofReal |f x| ^ r) := by fun_prop
  refine (lintegral_mono h).trans ?_
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_add_left hm]
  exact mul_le_mul_right (add_le_add h1 h2) _

omit [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [Nontrivial E]
    [BorelSpace E] [μ.IsAddHaarMeasure] in
private theorem upgrade {V : ℕ × ℕ → E → ℝ}
    (hV : ∀ a, Measurable (V a))
    (hl : Tendsto (fun a => lpMoment μ (V a) 1) atTop (𝓝 0))
    {K : ℝ≥0∞} (hk : K ≠ ∞) (hb : ∀ a, lpMoment μ (V a) r ≤ K)
    (hq : 1 ≤ q) (hqr : q < r) :
    Tendsto (fun a => lpMoment μ (V a) q) atTop (𝓝 0) := by
  rcases hq.eq_or_lt with he | hq'
  · exact he ▸ hl
  let t := (r-q)/(r-1)
  have ht : 0 < t := div_pos (by linarith) (by linarith)
  have ht' : t < 1 := (div_lt_one (by linarith : 0 < r-1)).mpr (by linarith)
  have h1 : 0 ≤ 1-t := by linarith
  have he : q = 1*t + r*(1-t) := by
    have hx : 0 < r-1 := by linarith
    unfold t
    field_simp
    ring
  have h := ENNReal.Tendsto.mul_const
    ((ENNReal.continuous_rpow_const (y := t)).continuousAt.tendsto.comp hl)
    (Or.inr (ENNReal.rpow_ne_top_of_nonneg h1 hk))
  simp only [Function.comp_def, ENNReal.zero_rpow_of_pos ht, zero_mul] at h
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h (fun _ => bot_le) ?_
  intro a
  rw [he]
  exact (momentInterpolation μ (hV a) zero_le_one (by linarith) ht ht').trans
    (mul_le_mul_right (ENNReal.rpow_le_rpow (hb a) h1) _)

omit [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [Nontrivial E]
    [BorelSpace E] [μ.IsAddHaarMeasure] in
private theorem complete [IsFiniteMeasure μ]
    (hU : ∀ i, Measurable (U i)) {K : ℝ≥0∞} (hk : K ≠ ∞)
    (hb : ∀ i, lpMoment μ (U i) r ≤ K)
    (hl : Tendsto (fun a : ℕ × ℕ => lpMoment μ (U a.1 - U a.2) 1) atTop (𝓝 0))
    (hq : 1 ≤ q) (hqr : q < r) :
    ∃ v : Lp ℝ (ENNReal.ofReal q) μ,
      Tendsto (fun i => eLpNorm (U i - ⇑v) (ENNReal.ofReal q) μ) atTop (𝓝 0) := by
  have hq' := zero_lt_one.trans_le hq
  have hr := hq'.trans hqr
  let _ : Fact (1 ≤ ENNReal.ofReal q) := ⟨ENNReal.one_le_ofReal.mpr hq⟩
  have hmem (i) : MemLp (U i) (ENNReal.ofReal q) μ :=
    (mem hr (hU i) (ne_top_of_le_ne_top hk (hb i))).mono_exponent
      (ENNReal.ofReal_le_ofReal hqr.le)
  let W := fun i => (hmem i).toLp _
  let V := fun a : ℕ × ℕ => U a.1 - U a.2
  have hV (a) : Measurable (V a) := (hU _).sub (hU _)
  have hK := ENNReal.mul_ne_top (ENNReal.ofReal_ne_top (r := (2:ℝ)^r))
    (ENNReal.add_ne_top.mpr ⟨hk,hk⟩)
  have hv := upgrade hV hl hK (fun a => difference hr (hU _) (hb _) (hb _)) hq hqr
  have hd : Tendsto (fun a : ℕ × ℕ => edist (W a.1) (W a.2)) atTop (𝓝 0) := by
    have h := (ENNReal.continuous_rpow_const (y := q⁻¹)).continuousAt.tendsto.comp hv
    rw [ENNReal.zero_rpow_of_pos (by positivity : 0 < q⁻¹)] at h
    refine h.congr' <| Eventually.of_forall fun a => ?_
    dsimp only [W, Function.comp_def]
    rw [Lp.edist_toLp_toLp, norm_eq hq' (hV a)]
  have hca : CauchySeq W := by
    refine EMetric.cauchySeq_iff.mpr fun ε he => ?_
    obtain ⟨a, ha⟩ := eventually_atTop.mp (hd.eventually (gt_mem_nhds he))
    exact ⟨max a.1 a.2, fun i hi j hj => ha (i, j)
      ⟨(le_max_left _ _).trans hi, (le_max_right _ _).trans hj⟩⟩
  obtain ⟨v, hv⟩ := cauchySeq_tendsto_of_complete hca
  refine ⟨v, (tendsto_iff_edist_tendsto_0.mp hv).congr' (Eventually.of_forall fun i => ?_)⟩
  rw [Lp.edist_def]
  exact eLpNorm_congr_ae ((hmem i).coeFn_toLp.sub (EventuallyEq.refl _ _))

/-- A bounded extension in the equivalent p-th-power norm, with a constant
independent of the function. No compactness is assumed of the extension. -/
def ExtensionDomain (μ : Measure E) (Ω : Set E) (s p : ℝ) :=
  ∃ K : ℝ≥0∞, K ≠ ∞ ∧ ∀ f : E → ℝ, Measurable f →
    lpMoment (μ.restrict Ω) f p + energy (μ.restrict Ω) f s p ≠ ∞ →
    ∃ F : E → ℝ, F =ᵐ[μ.restrict Ω] f ∧ Measurable F ∧
      lpMoment μ F p + energy μ F s p ≤
        K * (lpMoment (μ.restrict Ω) f p + energy (μ.restrict Ω) f s p)

-- claim: F7-result-6@1
/-- Corollary 7.2, pp. 53–54. Every bounded sequence on a bounded extension
domain has a single subsequence converging in each subcritical Lq. The
proof includes compactness in L¹ and the full-space endpoint estimate. -/
theorem compactness (hp : 1 ≤ p) (hs : 0 < s) (hsp : s*p < dim E)
    (ho : IsOpen Ω) (hΩ : Bornology.IsBounded Ω) (ext : ExtensionDomain μ Ω s p)
    (hU : ∀ i, Measurable (U i)) (hM : M ≠ ∞)
    (hb : ∀ i, lpMoment (μ.restrict Ω) (U i) p + energy (μ.restrict Ω) (U i) s p ≤ M) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧
      ∀ q : ℝ, 1 ≤ q → q < dim E * p / (dim E - s*p) →
        ∃ v : Lp ℝ (ENNReal.ofReal q) (μ.restrict Ω),
          Tendsto (fun i => eLpNorm (U (φ i) - ⇑v) (ENNReal.ofReal q) (μ.restrict Ω))
            atTop (𝓝 0) := by
  let _ := FiniteDimensional.proper ℝ E
  have hfin : IsFiniteMeasure (μ.restrict Ω) := isFiniteMeasure_restrict.mpr hΩ.measure_lt_top.ne
  obtain ⟨K, hK, extension⟩ := ext
  choose F he hm hF using fun i => extension (U i) (hU i) (ne_top_of_le_ne_top hM (hb i))
  have h (i) : BoundedData μ (F i) s p (K*M) := by
    have h' := (hF i).trans (mul_le_mul_right (hb i) K)
    exact ⟨hm i, (le_add_of_nonneg_right bot_le).trans h', (le_add_of_nonneg_left bot_le).trans h'⟩
  have hKM := ENNReal.mul_ne_top hK hM
  obtain ⟨φ, hφ, hlim⟩ := extract hp hs ho.measurableSet hΩ hKM h
  obtain ⟨B, hB, h₁⟩ := endpoint hp hs hsp rfl hKM h Ω
  refine ⟨φ, hφ, fun q hq hqr => ?_⟩
  obtain ⟨v, hv⟩ := complete (μ := μ.restrict Ω) (U := F ∘ φ) (fun i => hm _) hB
    (fun i => h₁ _) hlim hq hqr
  refine ⟨v, hv.congr' (Eventually.of_forall fun i => ?_)⟩
  exact eLpNorm_congr_ae ((he (φ i)).sub (EventuallyEq.refl _ _))

#print axioms compactness

end NonLocalLib.Application.F7Compact
