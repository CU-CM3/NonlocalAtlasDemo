module

public import Mathlib.Probability.Distributions.Poisson.Basic
public import NonLocalLib.Application.H5ClockFrozen
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Geometry.Manifold.SmoothApprox
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# H5 · Poisson marks and their effect on a deterministic mesh
-/

@[expose] public section
noncomputable section

namespace NonLocalLib.Application.H5Path
open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal

namespace Action
variable {B : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B]
    [CompleteSpace B] {r s t u h : ℝ} {x y : B}
variable (A : Action B) {G : B →L[ℝ] B}

/-- The two orders of applying an operator and a time step. The key bound
will be linear in time before division. -/
def deviation (G : B →L[ℝ] B) (x : B) (t : ℝ) :=
  t⁻¹ • (A.T t (G x) - G (A.T t x))

omit [CompleteSpace B] in
theorem deviation_sub (x y : B) (G : B →L[ℝ] B) (t : ℝ) :
    A.deviation G (x-y) t = A.deviation G x t - A.deviation G y t := by
  simp only [deviation,map_sub,smul_sub]
  abel

#print axioms deviation_sub

end Action

end NonLocalLib.Application.H5Path

namespace NonLocalLib.Application.H5Path
open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal

open H5 H5RoundTwo
variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [MeasurableSpace X] [BorelSpace X] [ProperSpace X] {d : ℕ}
    {A : Action (Phase X)} {F : Coefficients X d}
    {D : Set (Phase X)} {L : Family X} {f : Payoff X} {C s t : ℝ}

omit [NormedSpace ℝ X] [MeasurableSpace X] [ProperSpace X] [BorelSpace X] in
theorem phase_size (g : Phase X) (hC : 0 ≤ C) (hg : ∀ z, |g z| ≤ C) :
    ‖g‖ ≤ C := by
  rw [← ZeroAtInftyContinuousMap.norm_toBCF_eq_norm]
  exact (BoundedContinuousFunction.norm_le hC).mpr hg

omit [MeasurableSpace X] [BorelSpace X] in
theorem tests_dense (X : Type*) [NormedAddCommGroup X] [NormedSpace ℝ X]
    [ProperSpace X] :
    Dense {g : Phase X | Test2 g} := by
  let : FiniteDimensional ℝ X := FiniteDimensional.of_locallyCompactSpace ℝ
  apply Metric.dense_iff.mpr
  intro f ε hε
  let d := ε/3
  have hd : 0 < d := by unfold d; positivity
  have hzero : Tendsto (⇑f) (cocompact (X × ℝ)) (𝓝 0) := zero_at_infty f
  obtain ⟨K,hK,hout⟩ := mem_cocompact.mp (hzero.eventually (Metric.ball_mem_nhds _ hd))
  let u := fun z => f z - min (max (f z) (-d)) d
  have hu : Continuous u := by unfold u; fun_prop
  have hsmall (z) : dist (u z) (f z) ≤ d := by
    rw [Real.dist_eq,show u z-f z = -min (max (f z) (-d)) d by unfold u; ring,abs_neg,abs_le]
    exact ⟨le_min (le_max_right _ _) (by linarith),min_le_right ..⟩
  obtain ⟨g,hg,hnear,hs⟩ := hu.exists_contDiff_approx 2 (ε:=fun _ => d)
    continuous_const (fun _ => hd)
  have hout' : ∀ z ∉ K, g z = 0 := by
    intro z hz
    by_contra hn
    apply hs hn
    have h : f z ∈ Metric.ball (0:ℝ) d := hout hz
    rw [Metric.mem_ball,Real.dist_eq,sub_zero,abs_lt] at h
    exact sub_eq_zero.mpr (by rw [max_eq_left h.1.le,min_eq_left h.2.le])
  have hlim : Tendsto g (cocompact _) (𝓝 0) :=
    tendsto_const_nhds.congr' (by
      filter_upwards [hK.compl_mem_cocompact] with z hz
      exact (hout' z hz).symm)
  let v : Phase X := ⟨⟨g,hg.continuous⟩,hlim⟩
  refine ⟨v,?_,hg,HasCompactSupport.intro hK hout'⟩
  rw [Metric.mem_ball,dist_eq_norm]
  apply lt_of_le_of_lt _ (show 2*d < ε by unfold d; linarith)
  apply phase_size _ (by positivity)
  intro z
  change |g z-f z| ≤ _
  rw [← Real.dist_eq]
  exact (dist_triangle _ (u z) _).trans ((add_le_add (hnear z).le (hsmall z)).trans_eq
    (two_mul d).symm)

#print axioms phase_size
#print axioms tests_dense

end NonLocalLib.Application.H5Path

namespace NonLocalLib.Application.H5Path
open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal

open ProbabilityTheory
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    (μ J : Measure E) [IsProbabilityMeasure μ] [IsProbabilityMeasure J]

open scoped MeasureTheory
def addMarks (μ J : Measure E) : ℕ → Measure E
  | 0 => μ
  | n+1 => (addMarks μ J n) ∗ J

def markedLaw (μ J : Measure E) (a : ℝ≥0) : Measure E :=
  (poissonMeasure a).bind (addMarks μ J)

omit [NormedSpace ℝ E] [BorelSpace E] [SecondCountableTopology E] in
theorem addMarks_prob (n : ℕ) : IsProbabilityMeasure (addMarks μ J n) := by
  induction n with
  | zero => rw [addMarks]; infer_instance
  | succ n ih => rw [addMarks]; infer_instance

omit [NormedSpace ℝ E] [BorelSpace E] [SecondCountableTopology E] in
theorem markedLaw_prob (a : ℝ≥0) : IsProbabilityMeasure (markedLaw μ J a) :=
  mix_prob (measurable_of_countable _) (addMarks_prob μ J)

theorem addMarks_char (n : ℕ) (ξ : StrongDual ℝ E) :
    charFunDual (addMarks μ J n) ξ = charFunDual μ ξ * charFunDual J ξ ^ n := by
  induction n with
  | zero => simp [addMarks]
  | succ n ih =>
    have := addMarks_prob μ J n
    rw [addMarks,charFunDual_conv,ih,pow_succ,mul_assoc]

open Complex in
theorem poisson_power (a : ℝ≥0) (z w : ℂ) :
    ∫ n, z * w^n ∂poissonMeasure a = z * exp (a * (w - 1)) := by
  rw [integral_poissonMeasure]
  calc
    _ = ∑' n : ℕ, (z * exp (-a)) * ((a * w)^n / (n.factorial : ℂ)) := by
      congr with n
      rw [Complex.real_smul]
      push_cast
      rw [mul_pow]
      ring
    _ = z * exp (a * (w - 1)) := by
      rw [tsum_mul_left, (NormedSpace.expSeries_div_hasSum_exp ((a : ℂ) * w)).tsum_eq,
        ← exp_eq_exp_ℂ,mul_assoc,← Complex.exp_add]
      congr 2
      ring

theorem markedLaw_char (a : ℝ≥0) (ξ : StrongDual ℝ E) :
    charFunDual (markedLaw μ J a) ξ =
      charFunDual μ ξ * Complex.exp (a * (charFunDual J ξ - 1)) := by
  have := markedLaw_prob μ J a
  let κ := Kernel.const Unit (poissonMeasure a)
  let η : Kernel ℕ E := ⟨addMarks μ J, measurable_of_countable _⟩
  let g := fun y => Complex.exp ((ξ y : ℂ) * Complex.I)
  have hi : Integrable g (markedLaw μ J a) := by
    apply (integrable_const (1:ℝ)).mono' (by unfold g; fun_prop)
    exact Eventually.of_forall fun y => by simp [g]
  rw [charFunDual_apply,← poisson_power]
  apply (Kernel.integral_comp (a:=()) (κ:=κ) (η:=η) (f:=g) hi).trans
  apply integral_congr_ae
  exact Eventually.of_forall fun n => addMarks_char μ J n ξ

#print axioms addMarks_prob
#print axioms markedLaw_prob
#print axioms addMarks_char
#print axioms poisson_power
#print axioms markedLaw_char

end NonLocalLib.Application.H5Path

namespace NonLocalLib.Application.H5Path
open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal

variable {U V : Type*} [MeasurableSpace U] [MeasurableSpace V]
    {μ : Measure U} [IsProbabilityMeasure μ] {B p : ℝ}

theorem avg_finite {g : U → ℝ} (hg : Measurable g) (hb : ∀ y, |g y| ≤ B) :
    Integrable g μ :=
  (integrable_const B).mono' hg.aestronglyMeasurable
    (Eventually.of_forall fun y => (Real.norm_eq_abs _).le.trans (hb y))

theorem avg_bound {g : U → ℝ} (hb : ∀ y, |g y| ≤ B) :
    |∫ y, g y ∂μ| ≤ B := by
  simpa only [Real.norm_eq_abs,probReal_univ,mul_one] using
    norm_integral_le_of_norm_le_const (μ:=μ) (f:=g)
      (Eventually.of_forall fun y => (Real.norm_eq_abs _).le.trans (hb y))

theorem rare_bound {g h : U → ℝ}
    (hg : Measurable g) (hh : Measurable h) (hB : 0 ≤ B)
    (hb : ∀ y, |g y| ≤ B) (hc : ∀ y, |h y| ≤ B)
    {s : Set U} (hs : MeasurableSet s) (hp : μ.real s ≤ p)
    (he : ∀ᵐ y ∂μ, y ∉ s → g y = h y) :
    |(∫ y, g y ∂μ) - ∫ y, h y ∂μ| ≤ 2*p*B := by
  rw [← integral_sub (avg_finite hg hb) (avg_finite hh hc),← Real.norm_eq_abs]
  have hi : Integrable (s.indicator (fun _ => 2*B)) μ :=
    (integrable_const _).indicator hs
  refine (norm_integral_le_of_norm_le hi ?_).trans ?_
  · filter_upwards [he] with y hy
    rw [Real.norm_eq_abs]
    by_cases hys : y ∈ s
    · rw [indicator_of_mem hys]
      exact (abs_sub _ _).trans ((add_le_add (hb y) (hc y)).trans_eq (two_mul _).symm)
    · simp [hys,hy hys]
  · rw [integral_indicator hs,setIntegral_const,smul_eq_mul]
    nlinarith [mul_le_mul_of_nonneg_right hp hB]

theorem avg_sub_bound {g h : U → ℝ}
    (hg : Integrable g μ) (hh : Integrable h μ) (hd : ∀ y, |g y-h y| ≤ B) :
    |(∫ y, g y ∂μ) - ∫ y, h y ∂μ| ≤ B := by
  rw [← integral_sub hg hh]
  exact avg_bound hd

#print axioms avg_finite
#print axioms avg_bound
#print axioms rare_bound
#print axioms avg_sub_bound

end NonLocalLib.Application.H5Path

namespace NonLocalLib.Application.H5Path
open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal

open ProbabilityTheory
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    (μ J : Measure E) [IsProbabilityMeasure μ] [IsProbabilityMeasure J]

theorem some_mark (a : ℝ≥0) : (poissonMeasure a).real ({0}ᶜ) ≤ a := by
  rw [probReal_compl_eq_one_sub (measurableSet_singleton _),poissonMeasure_real_singleton]
  simp only [pow_zero,mul_one,Nat.factorial_zero, Nat.cast_one, div_one]
  linarith [Real.add_one_le_exp (-(a:ℝ))]

omit [NormedSpace ℝ E] [BorelSpace E] [SecondCountableTopology E] in
theorem markedLaw_cost (a : ℝ≥0) {g : E → ℝ} {B : ℝ}
    (hg : Measurable g) (hB : 0 ≤ B) (hb : ∀ y, |g y| ≤ B) :
    |(∫ y, g y ∂markedLaw μ J a) - ∫ y, g y ∂μ| ≤ 2*(a:ℝ)*B := by
  rw [markedLaw,mix_integral (measurable_of_countable _) (addMarks_prob μ J) hg hb]
  have h := rare_bound (g:=fun n => ∫ y, g y ∂addMarks μ J n) (h:=fun _ => ∫ y, g y ∂μ)
    (measurable_of_countable _) measurable_const hB
    (fun n => by have := addMarks_prob μ J n; exact avg_bound hb)
    (fun _ => avg_bound hb)
    (measurableSet_singleton _).compl (some_mark a) (Eventually.of_forall fun n hn => by
      simp only [mem_compl_iff,mem_singleton_iff,not_not] at hn
      rw [hn,addMarks])
  simpa using h

variable {U V : Type*} [MeasurableSpace U] [MeasurableSpace V]
    {k : U → Measure V} {g : V → ℝ}

theorem meas_avg (hk : Measurable k) (hg : Measurable g) :
    Measurable fun x => ∫ y, g y ∂k x :=
  (StronglyMeasurable.integral_kernel (κ:=⟨k,hk⟩) hg.stronglyMeasurable).measurable

#print axioms some_mark
#print axioms markedLaw_cost
#print axioms meas_avg

end NonLocalLib.Application.H5Path

namespace NonLocalLib.Application.H5Path
open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal

open H5 H5RoundTwo
variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [MeasurableSpace X] [BorelSpace X] [ProperSpace X] {d : ℕ}
    {A : Action (Phase X)} {F : Coefficients X d}
    {D : Set (Phase X)} {L : Family X} {f : Payoff X} {C s t : ℝ}

open ProbabilityTheory
variable {W : Frozen X} {J : X × ℝ → Measure (X × ℝ)} {a : ℝ≥0}
    {z : X × ℝ} {c B : ℝ}

/-- A finite-rate increment distribution. We allow zero increments;
neither component of the decomposition needs to be clock independent. -/
structure JointExponent (W : Frozen X) (J : X × ℝ → Measure (X × ℝ)) (a : ℝ≥0) : Prop where
  law : ∀ z, IsProbabilityMeasure (J z)
  shift : ∀ z c ξ, W.symbol (z+(0,c)) ξ + a * (charFunDual (J (z+(0,c))) ξ - 1) =
    W.symbol z ξ + a * (charFunDual (J z) ξ - 1)

def fullStep (W : Frozen X) (J : X × ℝ → Measure (X × ℝ)) (a r : ℝ≥0)
    (z : X × ℝ) : Measure (X × ℝ) :=
  markedLaw (W.step r z) (J z) (a*r)

theorem JointExponent.step_char (h : JointExponent W J a) (r : ℝ≥0)
    (z : X × ℝ) (ξ : StrongDual ℝ (X × ℝ)) :
    charFunDual (fullStep W J a r z) ξ = Complex.exp ((ξ z : ℂ)*Complex.I) *
      Complex.exp ((r:ℂ)*(W.symbol z ξ + a * (charFunDual (J z) ξ - 1))) := by
  have := W.prob r r.2 z
  have := h.law z
  rw [fullStep,markedLaw_char,W.exponent (r:ℝ) r.2,mul_assoc,← Complex.exp_add]
  push_cast
  congr 2
  ring

theorem JointExponent.step_shift (h : JointExponent W J a) (r : ℝ≥0)
    (c : ℝ) (z : X × ℝ) :
    fullStep W J a r (move c z) = (fullStep W J a r z).map (move c) := by
  have hp (y : X × ℝ) : IsProbabilityMeasure (fullStep W J a r y) := by
    have := W.prob r r.2 y
    have := h.law y
    exact markedLaw_prob ..
  have hme : move (X:=X) c = fun y => y + (0,c) := by
    funext y
    exact Prod.ext (add_zero _).symm rfl
  rw [hme]
  apply Measure.ext_of_charFunDual
  funext ξ
  rw [charFunDual_map_add_const,h.step_char,h.step_char,map_add,
    Complex.ofReal_add,add_mul,Complex.exp_add,h.shift]
  ring

theorem JointExponent.step_cost (h : JointExponent W J a) (r : ℝ≥0)
    (c : ℝ) (z : X × ℝ) {g : X × ℝ → ℝ} (hg : Measurable g)
    (hB : 0 ≤ B) (hb : ∀ y, |g y| ≤ B) :
    |(∫ y, g y ∂W.step r (move c z)) - ∫ y, g (move c y) ∂W.step r z| ≤
      4*a*(r:ℝ)*B := by
  have hp := W.prob r r.2
  have hj := h.law
  have h₁ := markedLaw_cost (W.step r (move c z)) (J (move c z)) (a*r) hg hB hb
  have h₂ := markedLaw_cost (W.step r z) (J z) (a*r) (hg.comp (move_meas c)) hB
    (fun y => hb (move c y))
  change |(∫ y, g y ∂fullStep W J a r (move c z)) - _| ≤ _ at h₁
  rw [h.step_shift,integral_map (move_meas c).aemeasurable hg.aestronglyMeasurable] at h₁
  simp only [Function.comp_apply,fullStep,NNReal.coe_mul] at h₁ h₂
  rw [abs_le] at h₁ h₂ ⊢
  constructor <;> linarith

#print axioms JointExponent.step_char
#print axioms JointExponent.step_shift
#print axioms JointExponent.step_cost

end NonLocalLib.Application.H5Path

namespace NonLocalLib.Application.H5Path
open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal

open H5 H5RoundTwo
variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [MeasurableSpace X] [BorelSpace X] [ProperSpace X] {d : ℕ}
    {A : Action (Phase X)} {F : Coefficients X d}
    {D : Set (Phase X)} {L : Family X} {f : Payoff X} {C s t : ℝ}

open ProbabilityTheory
variable {W : Frozen X} {J : X × ℝ → Measure (X × ℝ)} {a : ℝ≥0}
    {z : X × ℝ} {c B : ℝ}

theorem JointExponent.grid_cost (h : JointExponent W J a) (r : ℝ≥0)
    (c : ℝ) (z : X × ℝ) (n : ℕ) {g : X × ℝ → ℝ} (hg : Measurable g)
    (hB : 0 ≤ B) (hb : ∀ y, |g y| ≤ B) :
    |(∫ y, g y ∂W.grid r (move c z) n) - ∫ y, g (move c y) ∂W.grid r z n| ≤
      n * (4*a*(r:ℝ)*B) := by
  induction n generalizing g with
  | zero => simp [Frozen.grid,integral_dirac]
  | succ n ih =>
    let k := W.step (r:ℝ)
    let v := fun u => ∫ y, g y ∂k u
    let w := fun u => ∫ y, g (move c y) ∂k u
    have hk := W.meas r r.2
    have hp := W.prob r r.2
    have hx := W.grid_prob (t:=r) r.2 z n
    have hy := W.grid_prob (t:=r) r.2 (move c z) n
    have hv : Measurable v := meas_avg hk hg
    have hw : Measurable w := meas_avg hk (hg.comp (move_meas c))
    have h₁ (u) : |v u| ≤ B := avg_bound hb
    have h₂ (u) : |w u| ≤ B := avg_bound (fun y => hb (move c y))
    have h₃ := ih hv h₁
    have h₄ := avg_sub_bound (μ:=W.grid r z n)
      (avg_finite (hv.comp (move_meas c)) (fun y => h₁ (move c y)))
      (avg_finite hw h₂) (fun y => h.step_cost r c y hg hB hb)
    rw [Frozen.grid,Frozen.grid,mix_integral hk hp hg hb,
      mix_integral (g:=fun y => g (move c y)) hk hp (hg.comp (move_meas c)) (fun y => hb (move c y))]
    rw [Nat.cast_succ,add_mul,one_mul]
    exact (abs_sub_le _ _ _).trans (add_le_add h₃ h₄)

theorem JointExponent.fixed_cost (h : JointExponent W J a) (r : ℝ≥0)
    (c : ℝ) (z : X × ℝ) (m : ℕ) (hm : 0 < m) {g : X × ℝ → ℝ}
    (hg : Measurable g) (hB : 0 ≤ B) (hb : ∀ y, |g y| ≤ B) :
    |(∫ y, g y ∂W.grid ((r:ℝ)/m) (move c z) m) -
        ∫ y, g (move c y) ∂W.grid ((r:ℝ)/m) z m| ≤ 4*a*(r:ℝ)*B := by
  have hf := h.grid_cost (r/m) c z m hg hB hb
  rw [NNReal.coe_div,NNReal.coe_natCast] at hf
  apply hf.trans_eq
  field_simp

#print axioms JointExponent.grid_cost
#print axioms JointExponent.fixed_cost

end NonLocalLib.Application.H5Path
