module

public import NonLocalLib.Application.H5ClockLimits
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# H5 · Second moments recovered from the characteristic exponent
-/

@[expose] public section
noncomputable section

namespace NonLocalLib.Application.H5Path
open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal

variable {U : Type*} [MeasurableSpace U] {μ : Measure U} [IsProbabilityMeasure μ]
    {Y : U → ℝ} {B t a : ℝ}

def wave (y t : ℝ) := Complex.exp (((t*y:ℝ):ℂ) * Complex.I)
def chord (y t : ℝ) := t⁻¹ • (wave y t - 1)

theorem wave_unit (y t : ℝ) : ‖wave y t‖ = 1 := Complex.norm_exp_ofReal_mul_I _

theorem wave_sq (y t : ℝ) : ‖wave y t - 1‖^2 = 2*(1-(wave y t).re) := by
  have hh := congrArg (fun a : ℝ => a^2) (wave_unit y t)
  simp only [Complex.sq_norm,Complex.normSq_apply,one_pow] at hh
  rw [Complex.sq_norm,Complex.normSq_apply,Complex.sub_re,Complex.sub_im,
    Complex.one_re,Complex.one_im]
  nlinarith

theorem wave_error (y t : ℝ) :
    ‖wave y t - 1 - (((t*y:ℝ):ℂ) * Complex.I)‖ ≤ 3*t^2*y^2 := by
  have hn : ‖((t*y:ℝ):ℂ) * Complex.I‖ = |t*y| := by simp
  by_cases hb : |t*y| ≤ 1
  · apply (Complex.norm_exp_sub_one_sub_id_le (hn.le.trans hb)).trans
    rw [hn,sq_abs,mul_pow]
    nlinarith only [mul_nonneg (sq_nonneg t) (sq_nonneg y)]
  have ht : ‖wave y t-1‖ ≤ 2 := by
    apply (norm_sub_le _ _).trans
    rw [wave_unit,norm_one]
    norm_num
  refine (norm_sub_le _ _).trans ?_
  rw [hn, mul_assoc, ← mul_pow,← sq_abs]
  nlinarith [sq_nonneg (|t*y|-1)]

theorem chord_limit (y : ℝ) :
    Tendsto (chord y) (𝓝[>] 0) (𝓝 ((y:ℂ)*Complex.I)) := by
  have hd : HasDerivAt (wave y) ((y:ℂ)*Complex.I) 0 := by
    have he := (((hasDerivAt_id' (0:ℝ)).mul_const y).ofReal_comp).mul_const Complex.I
    unfold wave
    simpa using he.cexp
  have ht := (hasDerivAt_iff_tendsto_slope_zero.mp hd).mono_left
    (show 𝓝[>] (0:ℝ) ≤ 𝓝[≠] 0 from nhdsGT_le_nhdsNE _)
  unfold chord
  simpa only [zero_add,show wave y 0 = 1 by simp [wave]] using ht

#print axioms wave_unit
#print axioms wave_sq
#print axioms wave_error
#print axioms chord_limit

end NonLocalLib.Application.H5Path

namespace NonLocalLib.Application.H5Path
open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal

variable {U : Type*} [MeasurableSpace U] {μ : Measure U} {g : ℝ → U → ℝ}
    {f : U → ℝ} {B : ℝ}

theorem real_fatou (hb : 0 ≤ B) (hm : Measurable f) (hf : ∀ x, 0 ≤ f x)
    (hg : ∀ t, Measurable (g t)) (hn : ∀ t x, 0 ≤ g t x)
    (hi : ∀ᶠ t in 𝓝[>] 0, Integrable (g t) μ ∧ ∫ x, g t x ∂μ ≤ B)
    (ht : ∀ x, Tendsto (fun t => g t x) (𝓝[>] 0) (𝓝 (f x))) :
    Integrable f μ ∧ (∫ x, f x ∂μ) ≤ B := by
  have he : ∫⁻ x, ENNReal.ofReal (f x) ∂μ ≤ ENNReal.ofReal B := by
    let u := fun t x => ENNReal.ofReal (g t x)
    have ha : ∀ x, liminf (fun t => u t x) (𝓝[>] 0) = ENNReal.ofReal (f x) :=
      fun x => (ENNReal.tendsto_ofReal (ht x)).liminf_eq
    simp_rw [← ha]
    refine (lintegral_liminf_le (μ:=μ) (u:=𝓝[>] 0) (f:=u)
      (fun t => (hg t).ennreal_ofReal)).trans ?_
    refine liminf_le_of_frequently_le ?_
    apply Eventually.frequently
    filter_upwards [hi] with t h
    unfold u
    rw [← ofReal_integral_eq_lintegral_ofReal h.1 (Eventually.of_forall (hn t))]
    exact ENNReal.ofReal_le_ofReal h.2
  have h₁ : Integrable f μ := ⟨hm.aestronglyMeasurable,
    (hasFiniteIntegral_iff_ofReal (Eventually.of_forall hf)).mpr (he.trans_lt ENNReal.ofReal_lt_top)⟩
  rw [← ofReal_integral_eq_lintegral_ofReal h₁ (Eventually.of_forall hf)] at he
  exact ⟨h₁,(ENNReal.ofReal_le_ofReal_iff hb).mp he⟩

#print axioms real_fatou

end NonLocalLib.Application.H5Path

namespace NonLocalLib.Application.H5Path
open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal

variable {U : Type*} [MeasurableSpace U] {μ : Measure U} [IsProbabilityMeasure μ]
    {Y : U → ℝ} {B t a : ℝ}

def QuietPhase (μ : Measure U) (Y : U → ℝ) (B : ℝ) :=
  ∀ᶠ t : ℝ in 𝓝[>] 0, ‖(∫ w, wave (Y w) t ∂μ) - 1‖ ≤ B*t^2

theorem wave_int (hY : Measurable Y) (t : ℝ) : Integrable (fun w => wave (Y w) t) μ := by
  apply (integrable_const (1:ℝ)).mono' (by unfold wave; fun_prop)
  exact Eventually.of_forall fun _ => (wave_unit _ _).le

theorem chord_int (hY : Measurable Y) (t : ℝ) : Integrable (fun w => ‖chord (Y w) t‖^2) μ := by
  have h : Integrable (fun w => (wave (Y w) t).re) μ :=
    Complex.reCLM.integrable_comp (wave_int hY t)
  simp_rw [chord,norm_smul,mul_pow,wave_sq]
  exact (((integrable_const (1:ℝ)).sub h).const_mul 2).const_mul _

theorem chord_identity (hY : Measurable Y) (t : ℝ) :
    (∫ w, ‖chord (Y w) t‖^2 ∂μ) =
      (t⁻¹)^2 * (2*(1 - (∫ w, wave (Y w) t ∂μ)).re) := by
  have h : Integrable (fun w => (wave (Y w) t).re) μ :=
    Complex.reCLM.integrable_comp (wave_int hY t)
  simp_rw [chord,norm_smul,mul_pow,wave_sq,Real.norm_eq_abs,sq_abs]
  rw [integral_const_mul, integral_const_mul, integral_sub (integrable_const _) h,
    integral_const,probReal_univ,one_smul,Complex.sub_re,Complex.one_re]
  have he : (∫ w, (wave (Y w) t).re ∂μ) = (∫ w, wave (Y w) t ∂μ).re :=
    Complex.reCLM.integral_comp_comm (wave_int hY t)
  rw [he]

theorem QuietPhase.bound (h : QuietPhase μ Y B) (hY : Measurable Y) :
    ∀ᶠ t : ℝ in 𝓝[>] 0, Integrable (fun w => ‖chord (Y w) t‖^2) μ ∧
      ∫ w, ‖chord (Y w) t‖^2 ∂μ ≤ 2*B := by
  filter_upwards [h,self_mem_nhdsWithin] with t hb ht
  have hp : 0 < t := ht
  refine ⟨chord_int hY t,?_⟩
  rw [chord_identity hY]
  rw [norm_sub_rev] at hb
  refine (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left ((Complex.re_le_norm _).trans hb) (by norm_num : (0:ℝ) ≤ 2))
    (sq_nonneg t⁻¹)).trans_eq ?_
  field_simp

#print axioms wave_int
#print axioms chord_int
#print axioms chord_identity
#print axioms QuietPhase.bound

end NonLocalLib.Application.H5Path

namespace NonLocalLib.Application.H5Path
open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal

variable {U : Type*} [MeasurableSpace U] {μ : Measure U} [IsProbabilityMeasure μ]
    {Y : U → ℝ} {B t a : ℝ}

theorem QuietPhase.moment (h : QuietPhase μ Y B) (hY : Measurable Y) (hb : 0 ≤ B) :
    MemLp Y 2 μ ∧ ∫ w, ‖Y w‖^2 ∂μ ≤ 2*B := by
  have hf : ∀ w, Tendsto (fun t => ‖chord (Y w) t‖^2) (𝓝[>] 0) (𝓝 (‖Y w‖^2)) := by
    intro w
    simpa using ((chord_limit (Y w)).norm.pow 2)
  have hg : ∀ t, Measurable (fun w => ‖chord (Y w) t‖^2) := by
    intro t
    unfold chord wave
    fun_prop
  obtain ⟨hi,he⟩ := real_fatou (μ:=μ) (f:=fun w => ‖Y w‖^2) (B:=2*B)
    (by positivity) (by fun_prop) (fun _ => sq_nonneg _)
    hg (fun _ _ => sq_nonneg _) (h.bound hY) hf
  exact ⟨(memLp_two_iff_integrable_sq_norm hY.aestronglyMeasurable).mpr hi,he⟩

theorem wave_first (hY : Measurable Y) (h : MemLp Y 2 μ) (t : ℝ) :
    ‖((∫ w, wave (Y w) t ∂μ) - 1) - (((t*(∫ w, Y w ∂μ):ℝ):ℂ)*Complex.I)‖ ≤
      (3*t^2)*(∫ w, ‖Y w‖^2 ∂μ) := by
  have hi := (memLp_two_iff_integrable_sq_norm hY.aestronglyMeasurable).mp h
  have hy : Integrable (fun w => (((t*Y w:ℝ):ℂ)*Complex.I)) μ :=
    (((h.integrable (by norm_num)).const_mul t).ofReal).mul_const _
  have hu : Integrable (fun w => wave (Y w) t - 1) μ := (wave_int hY t).sub (integrable_const _)
  have hb := norm_integral_le_of_norm_le
    (f:=fun w => wave (Y w) t - 1 - (((t*Y w:ℝ):ℂ)*Complex.I))
    (hi.const_mul (3*t^2))
    (Eventually.of_forall fun w => by simpa using wave_error (Y w) t)
  rw [integral_sub hu hy,integral_sub (wave_int hY t) (integrable_const _),
    integral_const,probReal_univ,one_smul,integral_mul_const,integral_complex_ofReal,
    integral_const_mul,integral_const_mul] at hb
  exact hb

theorem QuietPhase.zero_mean (h : QuietPhase μ Y B) (hY : Measurable Y) (hb : 0 ≤ B) :
    ∫ w, Y w ∂μ = 0 := by
  obtain ⟨h₂,hb'⟩ := h.moment hY hb
  have hp : ∀ᶠ t in 𝓝[>] (0:ℝ), |∫ w, Y w ∂μ| ≤ 7*B*t := by
    filter_upwards [h,self_mem_nhdsWithin] with t ht ht'
    have hpos : 0 < t := ht'
    have hs := wave_first hY h₂ t
    have hq := norm_sub_le ((∫ w, wave (Y w) t ∂μ)-1)
      (((∫ w, wave (Y w) t ∂μ)-1)-(((t*(∫ w, Y w ∂μ):ℝ):ℂ)*Complex.I))
    rw [sub_sub_cancel,norm_mul,Complex.norm_I,mul_one,Complex.norm_real,
      Real.norm_eq_abs,abs_mul,abs_of_pos hpos] at hq
    apply le_of_mul_le_mul_left _ hpos
    linarith only [hs,ht,hq,mul_le_mul_of_nonneg_left hb' (sq_nonneg t)]
  have hh := ge_of_tendsto ((show Tendsto id (𝓝[>] (0:ℝ)) (𝓝 0) from
    tendsto_id.mono_left nhdsWithin_le_nhds).const_mul (7*B)) hp
  simpa using hh

#print axioms QuietPhase.moment
#print axioms wave_first
#print axioms QuietPhase.zero_mean

end NonLocalLib.Application.H5Path

namespace NonLocalLib.Application.H5Path
open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal

variable {U : Type*} [MeasurableSpace U] {μ : Measure U} [IsProbabilityMeasure μ]
    {Y : U → ℝ} {B t a : ℝ}
variable {V : Type*} [MeasurableSpace V] {ν : Measure V} {f : V → ℝ}
    {h Q b q : ℝ}

def jumpExponent (ν : Measure V) (f : V → ℝ) (t : ℝ) : ℂ :=
  ∫ v, wave (f v) t - 1 - (((t*f v:ℝ):ℂ)*Complex.I) ∂ν

def centeredExponent (h q : ℝ) (ν : Measure V) (f : V → ℝ) (t : ℝ) : ℂ :=
  (h:ℂ) * (jumpExponent ν f t - ((q*t^2/2 : ℝ) : ℂ))

/-- The Lévy exponent of a drift-free projection at duration h.
Here q is the squared diffusion coefficient of that projection. -/
structure Projection (μ : Measure U) (Y : U → ℝ) (ν : Measure V)
    (f : V → ℝ) (h q : ℝ) : Prop where
  time : 0 ≤ h
  gauss : 0 ≤ q
  finite : Integrable (fun v => (f v)^2) ν
  exponent : ∀ t : ℝ, (∫ w, wave (Y w) t ∂μ) = Complex.exp (centeredExponent h q ν f t)

theorem jump_exponent_bound (hi : Integrable (fun v => (f v)^2) ν) (t : ℝ) :
    ‖jumpExponent ν f t‖ ≤ 3*t^2*(∫ v, (f v)^2 ∂ν) := by
  unfold jumpExponent
  rw [← integral_const_mul]
  exact norm_integral_le_of_norm_le (hi.const_mul _)
    (Eventually.of_forall fun v => wave_error (f v) t)

theorem centered_bound (hh : 0 ≤ h) (hq : 0 ≤ q)
    (hi : Integrable (fun v => (f v)^2) ν)
    (he : q + (∫ v, (f v)^2 ∂ν) ≤ Q) (t : ℝ) :
    ‖centeredExponent h q ν f t‖ ≤ 3*h*Q*t^2 := by
  rw [centeredExponent,norm_mul,Complex.norm_real,Real.norm_of_nonneg hh]
  refine (mul_le_mul_of_nonneg_left (norm_sub_le _ _) hh).trans ?_
  rw [Complex.norm_real, Real.norm_of_nonneg (by positivity : 0 ≤ q*t^2/2)]
  have hh' : ‖jumpExponent ν f t‖ + q*t^2/2 ≤ 3*Q*t^2 := by
    linarith only [jump_exponent_bound hi t, mul_le_mul_of_nonneg_right he (sq_nonneg t),
      mul_nonneg hq (sq_nonneg t)]
  linarith only [mul_le_mul_of_nonneg_left hh' hh]

omit [IsProbabilityMeasure μ] in
theorem Projection.quiet (hY : Projection μ Y ν f h q)
    (he : q + (∫ v, (f v)^2 ∂ν) ≤ Q) :
    QuietPhase μ Y (6*h*Q) := by
  have ht : Tendsto (fun t : ℝ => 3*h*Q*t^2) (𝓝[>] 0) (𝓝 0) := by
    have hh : Continuous (fun t : ℝ => 3*h*Q*t^2) := by fun_prop
    simpa using hh.continuousWithinAt (x:=0) (s:=Ioi 0) |>.tendsto
  filter_upwards [ht.eventually_le_const zero_lt_one] with t h'
  rw [hY.exponent]
  have hc := centered_bound hY.time hY.gauss hY.finite he t
  exact (Complex.norm_exp_sub_one_le (hc.trans h')).trans (by linarith only [hc])

#print axioms jump_exponent_bound
#print axioms centered_bound
#print axioms Projection.quiet

end NonLocalLib.Application.H5Path

namespace NonLocalLib.Application.H5Path
open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal

variable {U : Type*} [MeasurableSpace U] {μ : Measure U} [IsProbabilityMeasure μ]
    {Y : U → ℝ} {B t a : ℝ}
variable {V : Type*} [MeasurableSpace V] {ν : Measure V} {f : V → ℝ}
    {h Q b q : ℝ}

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {g : U → H} {n : ℕ}

structure Axes (H : Type*) [NormedAddCommGroup H] [NormedSpace ℝ H] (n : ℕ) where
  atIndex : Fin n → H →L[ℝ] ℝ
  parseval : ∀ v, ‖v‖^2 = ∑ i, (atIndex i v)^2

structure Pulses (μ : Measure U) (g : U → H) (ν : Measure V) (e : Axes H n)
    (h Q : ℝ) : Prop where
  time : 0 ≤ h
  size : 0 ≤ Q
  components : ∃ (f : Fin n → V → ℝ) (q : Fin n → ℝ),
    (∀ i, Projection μ (fun w => e.atIndex i (g w)) ν (f i) h (q i)) ∧
    ∑ i, (q i + ∫ v, (f i v)^2 ∂ν) ≤ Q

variable {e : Axes H n}

omit [CompleteSpace H] in
theorem Pulses.squares (hY : Pulses μ g ν e h Q) (hg : StronglyMeasurable g) :
    MemLp g 2 μ ∧ ∫ w, ‖g w‖^2 ∂μ ≤ 12*h*Q := by
  obtain ⟨f,q,hp,hq⟩ := hY.components
  let D := fun i => q i + ∫ v, (f i v)^2 ∂ν
  have hd (i) : 0 ≤ D i := add_nonneg (hp i).gauss (integral_nonneg fun _ => sq_nonneg _)
  have hi (i) : Integrable (fun w => (e.atIndex i (g w))^2) μ ∧
      ∫ w, (e.atIndex i (g w))^2 ∂μ ≤ 12*h*D i := by
    have hh := ((hp i).quiet le_rfl).moment
      ((e.atIndex i).continuous.comp_stronglyMeasurable hg).measurable
      (mul_nonneg (mul_nonneg (by norm_num) hY.time) (hd i))
    rw [memLp_two_iff_integrable_sq_norm hh.1.aestronglyMeasurable] at hh
    simp only [Real.norm_eq_abs,sq_abs] at hh
    exact ⟨hh.1,hh.2.trans_eq (by unfold D; ring)⟩
  have hh (i : Fin n) (_ : i ∈ Finset.univ) := (hi i).1
  rw [memLp_two_iff_integrable_sq_norm hg.aestronglyMeasurable]
  simp_rw [e.parseval]
  refine ⟨integrable_finsetSum _ hh,?_⟩
  rw [integral_finsetSum _ hh]
  refine (Finset.sum_le_sum (fun i _ => (hi i).2)).trans ?_
  rw [← Finset.mul_sum]
  exact mul_le_mul_of_nonneg_left hq (mul_nonneg (by norm_num) hY.time)

theorem Pulses.mean (hY : Pulses μ g ν e h Q) (hg : StronglyMeasurable g) :
    ∫ w, g w ∂μ = 0 := by
  have hi := (hY.squares hg).1.integrable (by norm_num)
  obtain ⟨f,q,hp,_⟩ := hY.components
  have hm (i) : e.atIndex i (∫ w, g w ∂μ) = 0 := by
    rw [← (e.atIndex i).integral_comp_comm hi]
    exact ((hp i).quiet le_rfl).zero_mean
      ((e.atIndex i).continuous.comp_stronglyMeasurable hg).measurable
      (mul_nonneg (mul_nonneg (by norm_num) hY.time)
        (add_nonneg (hp i).gauss (integral_nonneg fun _ => sq_nonneg _)))
  have hz := e.parseval (∫ w, g w ∂μ)
  simpa [hm] using hz

#print axioms Pulses.squares
#print axioms Pulses.mean

end NonLocalLib.Application.H5Path
