module

public import NonLocalLib.Application.E6Coercivity
public import NonLocalLib.Kernel.ImplicitFlow
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# E6 · Critical moment dissipation for the fractional porous medium flow

De Pablo, Quirós, Rodríguez and Vázquez, arXiv:1104.0306v1,
Proposition 8.3 (p. 24) and Theorem 9.4 (p. 33). The tests are
Lipschitz functions of the pressure, cut off at small values. We
derive their admissibility in the whole-space L² energy class and
pass to the power pairing using Fatou. A direct level-set argument
supplies coercivity, including the correct exponent of the moment.
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.E6Dissipation
open Real MeasureTheory Filter Set Metric Module E12Energy E6Coercivity
open NonLocalLib.Kernel ImplicitFlow
open scoped ENNReal Topology

variable {m p σ A B x y a b : ℝ}

theorem pos_pressure (hm : 0 < m) (hx : 0 ≤ x) : pressure m x = x^m := by
  rw [pressure,max_eq_left hx,max_eq_right (neg_nonpos.mpr hx),zero_rpow hm.ne',sub_zero]

theorem neg_pressure (hm : 0 < m) (hx : x ≤ 0) : pressure m x = -(-x)^m := by
  rw [pressure,max_eq_right hx,max_eq_left (neg_nonneg.mpr hx),zero_rpow hm.ne',zero_sub]

theorem size (hm : 0 < m) (x : ℝ) : |pressure m x| = |x|^m := by
  rcases le_total 0 x with h|h
  · rw [pos_pressure hm h,abs_of_nonneg (rpow_nonneg h _),abs_of_nonneg h]
  · rw [neg_pressure hm h,abs_neg,abs_of_nonneg (rpow_nonneg (neg_nonneg.mpr h) _),abs_of_nonpos h]

theorem iterate_power (hm : 0 < m) (ha : 0 < a) (x : ℝ) :
    pressure a (pressure m x) = pressure (m*a) x := by
  rcases le_total 0 x with h|h
  · rw [pos_pressure hm h,pos_pressure ha (rpow_nonneg h _),
      pos_pressure (mul_pos hm ha) h,rpow_mul h]
  · have hy := neg_nonneg.mpr h
    rw [neg_pressure hm h,neg_pressure ha (neg_nonpos.mpr (rpow_nonneg hy _)),
      neg_pressure (mul_pos hm ha) h,neg_neg,rpow_mul hy]

def k (m : ℝ) := 1 - (2:ℝ)⁻¹ ^ m

theorem k_pos (hm : 0 < m) : 0 < k m := by
  unfold k
  exact sub_pos.mpr (rpow_lt_one (by norm_num) (by norm_num) hm)

theorem gap (hm : 0 < m) (h : |y| < |x| / 2) :
    k m * |x|^m ≤ |pressure m x - pressure m y| := by
  have h1 := rpow_le_rpow (abs_nonneg _) h.le hm.le
  rw [div_eq_inv_mul,mul_rpow (by norm_num) (abs_nonneg _)] at h1
  have h2 := abs_sub_abs_le_abs_sub (pressure m x) (pressure m y)
  rw [size hm,size hm] at h2
  unfold k
  linarith only [h1,h2]

theorem product_pos {f g : ℝ → ℝ} (hf : Monotone f) (hg : Monotone g) (x y : ℝ) :
    0 ≤ (f x - f y) * (g x - g y) := by
  rcases le_total x y with h|h
  · exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr (hf h)) (sub_nonpos.mpr (hg h))
  · exact mul_nonneg (sub_nonneg.mpr (hf h)) (sub_nonneg.mpr (hg h))

def harmless (m a : ℝ) := (k m * k a)⁻¹

theorem gap_product (hm : 0 < m) (ha : 0 < a) (h : |y| < |x| / 2) :
    |x|^(m+a) ≤ harmless m a * ((pressure m x-pressure m y)*(pressure a x-pressure a y)) := by
  have hx := (abs_nonneg y).trans_lt h
  have h0 : 0 < |x| := by linarith
  have h1 := mul_le_mul (gap hm h) (gap ha h) (mul_nonneg (k_pos ha).le (by positivity))
    (abs_nonneg _)
  rw [← abs_mul, abs_of_nonneg (product_pos (pressure_strict hm).monotone
    (pressure_strict ha).monotone x y),mul_mul_mul_comm,← rpow_add h0] at h1
  exact (le_inv_mul_iff₀ (mul_pos (k_pos hm) (k_pos ha))).mpr h1

def ε (n : ℕ) : ℝ := ((n:ℝ)+1)⁻¹

theorem ε_pos (n : ℕ) : 0 < ε n := by unfold ε; positivity

theorem ε_lim : Tendsto ε atTop (𝓝 0) :=
  (tendsto_atTop_add_const_right atTop 1 tendsto_natCast_atTop_atTop).inv_tendsto_atTop

def trim (a : ℝ) (n : ℕ) (x : ℝ) := (max x (ε n))^a - (max (-x) (ε n))^a

theorem trim_mono (ha : 0 < a) (n : ℕ) : Monotone (trim a n) := by
  intro x y h
  exact sub_le_sub (rpow_le_rpow ((ε_pos _).le.trans (le_max_right _ _))
    (max_le_max h le_rfl) ha.le) (rpow_le_rpow ((ε_pos _).le.trans (le_max_right _ _))
    (max_le_max (neg_le_neg h) le_rfl) ha.le)

theorem trim_lim (ha : 0 < a) (x : ℝ) :
    Tendsto (fun n => trim a n x) atTop (𝓝 (pressure a x)) := by
  exact ((continuous_rpow_const ha.le).continuousAt.tendsto.comp
    (tendsto_const_nhds.max ε_lim)).sub
      ((continuous_rpow_const ha.le).continuousAt.tendsto.comp (tendsto_const_nhds.max ε_lim))

theorem trim_zero (n : ℕ) (a : ℝ) (hx : |x| ≤ ε n) : trim a n x = 0 := by
  rw [trim,max_eq_right (abs_le.mp hx).2,max_eq_right (neg_le.mpr (abs_le.mp hx).1), sub_self]

theorem trim_size (ha : 0 < a) (n : ℕ) (x : ℝ) : |trim a n x| ≤ |x|^a := by
  have ht := ε_pos n
  by_cases h : |x| ≤ ε n
  · rw [trim_zero n a h,abs_zero]
    positivity
  have h := lt_of_not_ge h
  rcases le_total 0 x with hx|hx
  · rw [abs_of_nonneg hx] at h ⊢
    rw [trim,max_eq_left h.le,max_eq_right ((neg_nonpos.mpr hx).trans ht.le),
      abs_of_nonneg (sub_nonneg.mpr (rpow_le_rpow ht.le h.le ha.le))]
    exact sub_le_self _ (rpow_nonneg ht.le _)
  · rw [abs_of_nonpos hx] at h ⊢
    rw [trim,max_eq_right (hx.trans ht.le),max_eq_left h.le,abs_sub_comm,
      abs_of_nonneg (sub_nonneg.mpr (rpow_le_rpow ht.le h.le ha.le))]
    exact sub_le_self _ (rpow_nonneg ht.le _)

theorem power_interval (ha : 0 < a) (hb : 0 < b) (h1 : x ∈ Icc b B) (h2 : y ∈ Icc b B) :
    |x^a - y^a| ≤ (a * max (b^(a-1)) (B^(a-1))) * |x-y| := by
  have hd (t : ℝ) (ht : t ∈ Icc b B) : HasDerivWithinAt (fun z : ℝ => z ^ a)
      (a * t^(a-1)) (Icc b B) t :=
    (Real.hasDerivAt_rpow_const (.inl (hb.trans_le ht.1).ne')).hasDerivWithinAt
  have hbound (t : ℝ) (ht : t ∈ Icc b B) :
      ‖a * t^(a-1)‖ ≤ a * max (b^(a-1)) (B^(a-1)) := by
    rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg ha.le (rpow_nonneg (hb.le.trans ht.1) _))]
    apply mul_le_mul_of_nonneg_left _ ha.le
    rcases le_total (a-1) 0 with h|h
    · exact (rpow_le_rpow_of_nonpos hb ht.1 h).trans (le_max_left _ _)
    · exact (rpow_le_rpow (hb.le.trans ht.1) ht.2 h).trans (le_max_right _ _)
  simpa only [Real.norm_eq_abs] using
    (convex_Icc b B).norm_image_sub_le_of_norm_hasDerivWithin_le hd hbound h2 h1

theorem trim_local (ha : 0 < a) (n : ℕ) (B : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x y, |x| ≤ B → |y| ≤ B →
      |trim a n x - trim a n y| ≤ C * |x-y| := by
  let b := ε n
  have hb : 0 < b := ε_pos n
  let L := a * max (b^(a-1)) ((max B b)^(a-1))
  have hl : 0 ≤ L := mul_nonneg ha.le ((rpow_nonneg hb.le _).trans (le_max_left _ _))
  refine ⟨L+L,add_nonneg hl hl,?_⟩
  have h (x y : ℝ) (hx : |x| ≤ B) (hy : |y| ≤ B) :
      |(max x b)^a - (max y b)^a| ≤ L * |x-y| := by
    have h1 : max x b ∈ Icc b (max B b) :=
      ⟨le_max_right _ _,max_le_max ((le_abs_self x).trans hx) le_rfl⟩
    have h2 : max y b ∈ Icc b (max B b) :=
      ⟨le_max_right _ _,max_le_max ((le_abs_self y).trans hy) le_rfl⟩
    exact (power_interval ha hb h1 h2).trans (mul_le_mul_of_nonneg_left
      (abs_max_sub_max_le_abs x y b) hl)
  intro x y hx hy
  have hh := h (-x) (-y) (by rwa [abs_neg]) (by rwa [abs_neg])
  rw [neg_sub_neg,abs_sub_comm y x] at hh
  rw [trim,trim,sub_sub_sub_comm,add_mul]
  exact (abs_sub _ _).trans (add_le_add (h x y hx hy) hh)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [Nontrivial E] [MeasurableSpace E] [BorelSpace E]
    {μ : Measure E} [μ.IsAddHaarMeasure] {u v d : E → ℝ} {c : ℝ}

def kernel (σ : ℝ) (z : E × E) := radial ((finrank ℝ E:ℝ)+σ) (z.1-z.2)

def form (σ : ℝ) (u v : E → ℝ) (z : E × E) :=
  (u z.1 - u z.2) * (v z.1 - v z.2) * kernel σ z

def test (m a : ℝ) (n : ℕ) (u : E → ℝ) (x : E) :=
  trim a n (pressure m (u x))

def EnergyTest (μ : Measure E) (σ : ℝ) (v : E → ℝ) : Prop :=
  Measurable v ∧ Integrable (fun x => (v x)^2) μ ∧ Integrable (form σ v v) (μ.prod μ)

omit [Nontrivial E] in
theorem form_meas (hu : Measurable u) (hv : Measurable v) (σ : ℝ) :
    Measurable (form σ u v) := by
  unfold form kernel radial
  fun_prop

omit [Nontrivial E] [FiniteDimensional ℝ E] [BorelSpace E] [NormedAddCommGroup E] [NormedSpace ℝ E] in
theorem test_meas (hu : Measurable u) (m a : ℝ) (n : ℕ) :
    Measurable (test m a n u) := by
  unfold test trim pressure
  fun_prop

omit [Nontrivial E] [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] in
theorem form_nonneg (σ : ℝ) {v : E → ℝ} (z : E × E) :
    0 ≤ form σ v v z := mul_nonneg (mul_self_nonneg _) (rad_nn _ _)

omit [Nontrivial E] [μ.IsAddHaarMeasure] in
theorem admissible (hm : 0 < m) (ha : 0 < a) (n : ℕ)
    (hu : Measurable u) (hi : Integrable u μ) (hb : ∀ᵐ x ∂μ, |u x| ≤ B)
    (he : Integrable (form σ (pressure m ∘ u) (pressure m ∘ u)) (μ.prod μ)) :
    EnergyTest μ σ (test m a n u) := by
  let R := B^m
  have h0 : ∀ᵐ x ∂μ, |pressure m (u x)| ≤ R := by
    filter_upwards [hb] with x hx
    rw [size hm]
    exact rpow_le_rpow (abs_nonneg _) hx hm.le
  have h1 := test_meas hu m a n
  refine ⟨h1,?_,?_⟩
  · let b := ε n ^ m⁻¹
    have hb' : 0 < b := rpow_pos_of_pos (ε_pos _) _
    refine (hi.abs.const_mul ((R^a)^2/b)).mono' (h1.pow_const (2:ℕ)).aestronglyMeasurable ?_
    filter_upwards [h0] with x hx
    rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
    by_cases h : |u x| ≤ b
    · have ht : |pressure m (u x)| ≤ ε n := by
        rw [size hm]
        have hw := rpow_le_rpow (abs_nonneg _) h hm.le
        rwa [show b^m = ε n by
          unfold b
          rw [← rpow_mul (ε_pos n).le,inv_mul_cancel₀ hm.ne',rpow_one]] at hw
      rw [test,trim_zero n a ht,zero_pow (by decide : (2:ℕ) ≠ 0)]
      positivity
    · have ht : |test m a n u x| ≤ R^a :=
        (trim_size ha _ _).trans (rpow_le_rpow (abs_nonneg _) hx ha.le)
      apply (sq_le_sq.mpr (ht.trans (le_abs_self _))).trans
      rw [div_mul_eq_mul_div]
      exact (le_div_iff₀ hb').mpr (mul_le_mul_of_nonneg_left (le_of_not_ge h) (sq_nonneg _))
  · obtain ⟨C,hC,h⟩ := trim_local ha n R
    refine (he.const_mul (C*C)).mono' (form_meas h1 h1 _).aestronglyMeasurable ?_
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae h0,
      Measure.quasiMeasurePreserving_snd.ae h0] with z hx hy
    rw [Real.norm_eq_abs,abs_of_nonneg (form_nonneg _ _)]
    have ht := h _ _ hx hy
    unfold form
    rw [← mul_assoc]
    apply mul_le_mul_of_nonneg_right _ (rad_nn _ _)
    have hq := mul_self_le_mul_self (abs_nonneg _) ht
    rw [abs_mul_abs_self, mul_mul_mul_comm C _ C _,abs_mul_abs_self] at hq
    exact hq

/-- The positive-time equation as a bilinear form on bounded whole-space
L² energy tests. The positive normalization of the form includes 1/2. -/
structure Equation (μ : Measure E) (σ m c : ℝ) (u d : E → ℝ) : Prop where
  measurable : Measurable u
  finite : Integrable u μ
  rate : Integrable d μ
  bounded : ∃ B : ℝ, ∀ᵐ x ∂μ, |u x| ≤ B
  pressure_energy : Integrable (form σ (pressure m ∘ u) (pressure m ∘ u)) (μ.prod μ)
  testable : ∀ v, EnergyTest μ σ v → (∃ B : ℝ, ∀ᵐ x ∂μ, |v x| ≤ B) →
    Integrable (form σ (pressure m ∘ u) v) (μ.prod μ) ∧
    (∫ x, d x * v x ∂μ) = -c * cost (form σ (pressure m ∘ u) v) μ

omit [Nontrivial E] [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] in
theorem form_positive (σ : ℝ) (u : E → ℝ) (m : ℝ) (a : ℝ) (n : ℕ)
    (ha : 0 < a) (z : E × E) :
    0 ≤ form σ (pressure m ∘ u) (test m a n u) z :=
  mul_nonneg (product_pos monotone_id (trim_mono ha n) _ _) (rad_nn _ _)

omit [Nontrivial E] [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] in
theorem form_lower (u : E → ℝ) (hm : 0 < m) (ha : 0 < a) (σ : ℝ) :
    Lower u (form σ (pressure m ∘ u) (pressure a ∘ u)) (m+a) σ (harmless m a) := by
  refine ⟨fun z => mul_nonneg (product_pos (pressure_strict hm).monotone
    (pressure_strict ha).monotone _ _) (rad_nn _ _),?_⟩
  intro x y h
  have hxy : x ≠ y := by
    rintro rfl
    linarith [abs_nonneg (u x)]
  have hp := norm_pos_iff.mpr (sub_ne_zero.mpr hxy)
  apply (gap_product hm ha h).trans_eq
  simp only [form,kernel,radial,Function.comp_apply,rpow_neg hp.le]
  field_simp

omit [Nontrivial E] [μ.IsAddHaarMeasure] in
theorem Equation.pairing (he : Equation μ σ m c u d) (hm : 0 < m)
    (ha : 0 < a) (hc : 0 < c) :
    Integrable (form σ (pressure m ∘ u) (pressure a ∘ u)) (μ.prod μ) ∧
    cost (form σ (pressure m ∘ u) (pressure a ∘ u)) μ ≤
      -(∫ x, d x * pressure a (u x) ∂μ) / c := by
  let α := a / m
  have hα : 0 < α := div_pos ha hm
  obtain ⟨B,hB⟩ := he.bounded
  let v := fun n => test m α n u
  have hlim (x : E) : Tendsto (fun n => v n x) atTop (𝓝 (pressure a (u x))) := by
    have h := trim_lim hα (pressure m (u x))
    rw [iterate_power hm hα,show m*α=a by unfold α; exact mul_div_cancel₀ _ hm.ne'] at h
    exact h
  have hv (n : ℕ) : ∀ᵐ x ∂μ, |v n x| ≤ B^a := by
    filter_upwards [hB] with x hx
    apply (trim_size hα n (pressure m (u x))).trans
    rw [← size hα, iterate_power hm hα,show m*α=a by unfold α; exact mul_div_cancel₀ _ hm.ne',
      size ha]
    exact rpow_le_rpow (abs_nonneg _) hx ha.le
  have hq (n : ℕ) := he.testable (v n) (admissible hm hα n he.measurable he.finite hB
    he.pressure_energy) ⟨_,hv n⟩
  have ht : Tendsto (fun n => ∫ x, d x * v n x ∂μ) atTop
      (𝓝 (∫ x, d x * pressure a (u x) ∂μ)) := by
    refine tendsto_integral_of_dominated_convergence (fun x => |d x| * B^a)
      (fun n => he.rate.aestronglyMeasurable.mul
        (test_meas he.measurable _ _ _).aestronglyMeasurable)
      (he.rate.abs.mul_const _) ?_ (Eventually.of_forall fun x => (hlim x).const_mul _)
    intro n
    filter_upwards [hv n] with x hx
    rw [Real.norm_eq_abs,abs_mul]
    exact mul_le_mul_of_nonneg_left hx (abs_nonneg _)
  have hφ (b : ℝ) : Measurable (pressure b ∘ u) := by
    have hu := he.measurable
    unfold pressure
    fun_prop
  refine bounded_limit (fun n => (hq n).1) (fun n =>
    form_positive σ u m α n hα) ?_ (ht.neg.div_const c) (form_meas (hφ m) (hφ a) _) ?_
  · intro n
    rw [(hq n).2,neg_mul,neg_neg,mul_div_cancel_left₀ _ hc.ne']
    exact le_rfl
  · intro z
    exact ((tendsto_const_nhds.mul ((hlim z.1).sub (hlim z.2))).mul_const _)

def slope (μ : Measure E) (p : ℝ) (u d : E → ℝ) :=
  p * ∫ x, d x * pressure (p-1) (u x) ∂μ

def strength (μ : Measure E) (m σ p c : ℝ) :=
  p * c / coeff μ p σ (harmless m (p-1))

omit [Nontrivial E] [BorelSpace E] in
theorem strength_pos (μ : Measure E) [μ.IsAddHaarMeasure] (σ : ℝ)
    (hm : 0 < m) (hp : 1 < p) (hc : 0 < c) : 0 < strength μ m σ p c :=
  div_pos (mul_pos (zero_lt_one.trans hp) hc)
    (coeff_pos _ _ _ (inv_pos.mpr (mul_pos (k_pos hm) (k_pos (sub_pos.mpr hp)))))

theorem Equation.dissipate (he : Equation μ σ m c u d) (hm : 0 < m) (hc : 0 < c)
    (hσ : 0 < σ) (hN : σ < (finrank ℝ E:ℝ)) (hp : 1 < p)
    (critical : p = (1-m) * (finrank ℝ E:ℝ) / σ)
    (hu : Integrable (fun x => |u x|^p) μ) :
    slope μ p u d ≤ -(strength μ m σ p c * powerMass μ p u ^ (1 - σ/(finrank ℝ E:ℝ))) := by
  have hp' := zero_lt_one.trans hp
  have ha := sub_pos.mpr hp
  have hA : 0 < harmless m (p-1) := inv_pos.mpr (mul_pos (k_pos hm) (k_pos ha))
  obtain ⟨hi,hb⟩ := he.pairing hm ha hc
  have hn := hσ.trans hN
  have hd : p - (m+(p-1)) = p * (σ / (finrank ℝ E:ℝ)) := by
    rw [critical]
    field_simp
    ring
  have h0 := (form_lower u hm ha σ).coercive hp' hσ hN hA hd hu hi
  have hC := coeff_pos μ p σ hA
  have h1 := h0.trans (mul_le_mul_of_nonneg_left hb hC.le)
  rw [le_neg_iff_add_nonpos_right]
  unfold slope strength
  field_simp at h1 ⊢
  nlinarith [mul_le_mul_of_nonneg_left h1 hp'.le]

end NonLocalLib.Application.E6Dissipation
