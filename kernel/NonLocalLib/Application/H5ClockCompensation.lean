module

public import NonLocalLib.Application.H5ClockMarked
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# H5 · Drift corrections and the total characteristic exponent
-/

@[expose] public section
noncomputable section

namespace NonLocalLib.Application.H5Path
open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    {M J : Measure E} {b : E → E} {B : ℝ}

def freq (ξ : StrongDual ℝ E) : E →L[ℝ] ℂ :=
  ξ.smulRight Complex.I

omit [MeasurableSpace E] [BorelSpace E] in
theorem freq_eq (ξ : StrongDual ℝ E) (y : E) :
    freq ξ y = (ξ y : ℂ) * Complex.I := by
  simp [freq,Complex.real_smul]

def expRemainder (ξ : StrongDual ℝ E) (q : E) : ℂ :=
  Complex.exp (freq ξ q) - 1 - freq ξ q

def truncated (ξ : StrongDual ℝ E) (b : E → E) (q : E) : ℂ :=
  Complex.exp (freq ξ q) - 1 - freq ξ (b q)

omit [MeasurableSpace E] [BorelSpace E] in
theorem exp_remainder_le (ξ : StrongDual ℝ E) (q : E) :
    ‖expRemainder ξ q‖ ≤ 3 * ‖freq ξ‖^2 * ‖q‖^2 := by
  have h : ‖freq ξ q‖^2 ≤ ‖freq ξ‖^2 * ‖q‖^2 := by
    rw [← mul_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) ((freq ξ).le_opNorm q) _
  by_cases hb : ‖freq ξ q‖ ≤ 1
  · exact (Complex.norm_exp_sub_one_sub_id_le hb).trans
      (by nlinarith [sq_nonneg ‖freq ξ q‖])
  have ht : ‖Complex.exp (freq ξ q)-1‖ ≤ 2 := by
    apply (norm_sub_le _ _).trans
    rw [freq_eq,Complex.norm_exp_ofReal_mul_I,norm_one]
    norm_num
  unfold expRemainder
  refine (norm_sub_le _ _).trans ?_
  nlinarith [sq_nonneg (‖freq ξ q‖-1)]

theorem exp_remainder_int (hM : Integrable (fun q => ‖q‖^2) M)
    (ξ : StrongDual ℝ E) : Integrable (expRemainder ξ) M := by
  apply (hM.const_mul (3 * ‖freq ξ‖^2)).mono'
  · exact (show Continuous (expRemainder ξ) by unfold expRemainder; fun_prop).aestronglyMeasurable
  exact Eventually.of_forall (exp_remainder_le ξ)

theorem truncated_int [SecondCountableTopology E]
    (hM : Integrable (fun q => ‖q‖^2) M)
    (hb : Integrable (fun q => q-b q) M) (ξ : StrongDual ℝ E) :
    Integrable (truncated ξ b) M := by
  refine ((exp_remainder_int hM ξ).add ((freq ξ).integrable_comp hb)).congr ?_
  apply Eventually.of_forall
  intro q
  simp only [Pi.add_apply,expRemainder,map_sub,truncated]
  abel

#print axioms freq_eq
#print axioms exp_remainder_le
#print axioms exp_remainder_int
#print axioms truncated_int

end NonLocalLib.Application.H5Path

namespace NonLocalLib.Application.H5Path
open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    {M J : Measure E} {b : E → E} {B : ℝ}

variable [CompleteSpace E]

theorem small_correction (hM : Integrable (fun q => ‖q‖^2) M)
    (hb : Integrable (fun q => q-b q) M) (ξ : StrongDual ℝ E) :
    ∫ q, truncated ξ b q ∂M =
      (∫ q, expRemainder ξ q ∂M) + freq ξ (∫ q, q - b q ∂M) := by
  rw [← (freq ξ).integral_comp_comm hb,← integral_add (exp_remainder_int hM ξ)
    ((freq ξ).integrable_comp hb)]
  apply integral_congr_ae
  exact Eventually.of_forall fun q => by simp only [truncated,expRemainder,map_sub]; abel

omit [CompleteSpace E] in
theorem oscillator_int [IsFiniteMeasure J] (ξ : StrongDual ℝ E) :
    Integrable (fun q => Complex.exp (freq ξ q)) J := by
  apply (integrable_const (1:ℝ)).mono' (by fun_prop)
  exact Eventually.of_forall fun q => by rw [freq_eq,Complex.norm_exp_ofReal_mul_I]

omit [CompleteSpace E] in
theorem large_truncated_int [IsFiniteMeasure J] (hb : Integrable b J)
    (ξ : StrongDual ℝ E) : Integrable (truncated ξ b) J :=
  ((oscillator_int ξ).sub (integrable_const _)).sub ((freq ξ).integrable_comp hb)

theorem large_correction [IsProbabilityMeasure J] (hb : Integrable b J)
    (ξ : StrongDual ℝ E) :
    ∫ q, truncated ξ b q ∂J = charFunDual J ξ - 1 - freq ξ (∫ q, b q ∂J) := by
  unfold truncated
  have hi : Integrable (fun q => Complex.exp (freq ξ q) - 1) J :=
    (oscillator_int ξ).sub (integrable_const _)
  rw [integral_sub hi ((freq ξ).integrable_comp hb),
    integral_sub (oscillator_int ξ) (integrable_const _),
    (freq ξ).integral_comp_comm hb, integral_const,probReal_univ,one_smul,charFunDual_apply]
  simp only [freq_eq]

#print axioms small_correction
#print axioms oscillator_int
#print axioms large_truncated_int
#print axioms large_correction

end NonLocalLib.Application.H5Path

namespace NonLocalLib.Application.H5Path
open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal

variable {E G : Type*} [MeasurableSpace E] [Zero E] [MeasurableSingletonClass E]
    [NormedAddCommGroup G] [NormedSpace ℝ G]
    {M J K : Measure E} {f : E → G}

def Away (K M J : Measure E) (a : ℝ≥0) : Prop :=
  K.restrict {0}ᶜ = (M + a • J).restrict {0}ᶜ

omit [MeasurableSpace E] [MeasurableSingletonClass E] [NormedSpace ℝ G] in
theorem off_indicator (hf : f 0 = 0) : ({0}ᶜ : Set E).indicator f = f := by
  ext x
  by_cases hx : x = 0
  · simp [hx,hf]
  simp [hx]

omit [NormedSpace ℝ G] in
theorem off_int_iff (hf : f 0 = 0) : Integrable f (K.restrict {0}ᶜ) ↔ Integrable f K := by
  change IntegrableOn f {0}ᶜ K ↔ _
  rw [← integrable_indicator_iff (measurableSet_singleton _).compl,off_indicator hf]

omit [NormedSpace ℝ G] in
theorem Away.int {a : ℝ≥0} (h : Away K M J a)
    (hf : f 0 = 0) (hi : Integrable f K) : Integrable f M := by
  rw [← off_int_iff hf,h, off_int_iff hf] at hi
  exact (integrable_add_measure.mp hi).1

theorem off_value (hf : f 0 = 0) :
    ∫ q, f q ∂K.restrict {0}ᶜ = ∫ q, f q ∂K := by
  rw [← integral_indicator (measurableSet_singleton _).compl,off_indicator hf]

theorem Away.split {a : ℝ≥0} (h : Away K M J a)
    (hf : f 0 = 0) (hm : Integrable f M) (hj : Integrable f J) :
    ∫ q, f q ∂K = (∫ q, f q ∂M) + a • ∫ q, f q ∂J := by
  have hi : Integrable f (a • J) := hj.smul_measure (c:=(a:ℝ≥0∞)) ENNReal.coe_ne_top
  rw [← off_value hf,h,off_value hf,integral_add_measure hm hi,integral_smul_nnreal_measure]

#print axioms off_indicator
#print axioms off_int_iff
#print axioms Away.int
#print axioms off_value
#print axioms Away.split

end NonLocalLib.Application.H5Path

namespace NonLocalLib.Application.H5Path
open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal

open H5 H5RoundTwo
variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [MeasurableSpace X] [BorelSpace X] [ProperSpace X] {d : ℕ}
    {A : Action (Phase X)} {F : Coefficients X d}
    {D : Set (Phase X)} {L : Family X} {f : Payoff X} {C s t : ℝ}

def Coefficients.box (F : Coefficients X d) (q : X × ℝ) : X × ℝ :=
  ∑ i, F.trunc q i • (F.e i,0)

structure BoxCut (b : X × ℝ → X × ℝ) : Prop where
  measured : Measurable b
  bounded : ∃ D : ℝ, 0 ≤ D ∧ ∀ q, ‖b q‖ ≤ D
  near : ∀ q, ‖q‖ ≤ 1 → b q = (q.1,0)

variable {b : X × ℝ → X × ℝ} {M K J : Measure (X × ℝ)} {a : ℝ≥0}

omit [NormedSpace ℝ X] [BorelSpace X] [ProperSpace X] in
theorem BoxCut.zero (h : BoxCut b) : b 0 = 0 := h.near _ (by simp)

omit [NormedSpace ℝ X] [BorelSpace X] [ProperSpace X] in
theorem BoxCut.offset (h : BoxCut b) {D : ℝ} (hD : 0 ≤ D) (hd : ∀ q, ‖b q‖ ≤ D)
    (q : X × ℝ) :
    ‖q - b q‖ ≤ min 1 (‖q.1‖^2 + |q.2|) + (1+D)*‖q‖^2 := by
  by_cases hs : ‖q‖ ≤ 1
  · have hv : |q.2| ≤ 1 := (le_max_right ‖q.1‖ ‖q.2‖).trans
      (by rw [← Prod.norm_def]; exact hs)
    rw [h.near _ hs]
    have e : ‖q - (q.1,0)‖ = |q.2| := by simp [Prod.norm_def]
    rw [e]
    apply le_add_of_le_of_nonneg _ (by positivity)
    exact le_min hv (le_add_of_nonneg_left (sq_nonneg _))
  refine (norm_sub_le _ _).trans ?_
  have h1 : 1 ≤ ‖q‖^2 := by nlinarith
  have hn : 0 ≤ min 1 (‖q.1‖^2 + |q.2|) := by positivity
  nlinarith [hd q,mul_le_mul_of_nonneg_left h1 hD]

omit [NormedSpace ℝ X] in
theorem BoxCut.offset_int (h : BoxCut b) (ha : Away K M J a)
    (hi : Integrable (fun q => min 1 (‖q.1‖^2 + |q.2|)) K)
    (hM : Integrable (fun q => ‖q‖^2) M) : Integrable (fun q => q-b q) M := by
  obtain ⟨D,hD,hd⟩ := h.bounded
  have hh := ha.int (by simp) hi
  apply (hh.add (hM.const_mul (1+D))).mono'
  · exact (measurable_id.sub h.measured).aestronglyMeasurable
  exact Eventually.of_forall (h.offset hD hd)

omit [NormedSpace ℝ X] in
theorem BoxCut.large_int (h : BoxCut b) [IsFiniteMeasure J] :
    Integrable b J := by
  obtain ⟨D,_,hd⟩ := h.bounded
  exact (integrable_const D).mono' h.measured.aestronglyMeasurable (Eventually.of_forall hd)

#print axioms BoxCut.zero
#print axioms BoxCut.offset
#print axioms BoxCut.offset_int
#print axioms BoxCut.large_int

end NonLocalLib.Application.H5Path

namespace NonLocalLib.Application.H5Path
open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal

open H5 H5RoundTwo
variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [MeasurableSpace X] [BorelSpace X] [ProperSpace X] {d : ℕ}
    {A : Action (Phase X)} {F : Coefficients X d}
    {D : Set (Phase X)} {L : Family X} {f : Payoff X} {C s t : ℝ}

variable {b : X × ℝ → X × ℝ} {M K J : Measure (X × ℝ)} {a : ℝ≥0}

def correctedDrift (b : X × ℝ → X × ℝ) (M J : Measure (X × ℝ)) (a : ℝ≥0)
    (v : X × ℝ) : X × ℝ :=
  v + (∫ q, q - b q ∂M) - (a:ℝ) • (∫ q, b q ∂J)

theorem BoxCut.regroup [IsProbabilityMeasure J] (h : BoxCut b)
    (ha : Away K M J a) (hi : Integrable (fun q => min 1 (‖q.1‖^2 + |q.2|)) K)
    (hM : Integrable (fun q => ‖q‖^2) M)
    (v : X × ℝ) (D : ℂ) (ξ : StrongDual ℝ (X × ℝ)) :
    (freq ξ (correctedDrift b M J a v) - D + (∫ q, expRemainder ξ q ∂M)) +
      a * (charFunDual J ξ - 1) =
    freq ξ v - D + ∫ q, truncated ξ b q ∂K := by
  have hb := h.offset_int ha hi hM
  have hv : Integrable b J := h.large_int
  have hz : truncated ξ b 0 = 0 := by simp [truncated,h.zero]
  rw [ha.split hz (truncated_int hM hb ξ) (large_truncated_int hv ξ),
    small_correction hM hb,large_correction hv,correctedDrift,map_sub,map_add,
    map_smul,NNReal.smul_def,Complex.real_smul,Complex.real_smul]
  ring

def Coefficients.velocity (F : Coefficients X d) (x : X) : X × ℝ :=
  (∑ i, F.b x i • (F.e i,0)) + F.γ x • (0,1)

def Coefficients.diffusion (F : Coefficients X d) (x : X)
    (ξ : StrongDual ℝ (X × ℝ)) : ℂ :=
  ((1/2:ℝ) * (∑ i, ∑ j, F.a x i j * ξ (F.e i,0) * ξ (F.e j,0)) : ℝ)

def Coefficients.symbol (F : Coefficients X d)
    (x : X) (ξ : StrongDual ℝ (X × ℝ)) : ℂ :=
  freq ξ (F.velocity x) - F.diffusion x ξ + ∫ q, truncated ξ F.box q ∂F.K x

#print axioms BoxCut.regroup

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

variable {Ω I G U D₀ : Type*} [MeasurableSpace Ω] [MeasurableSpace I]
    [NormedAddCommGroup G] [MeasurableSpace U] [MeasurableSpace D₀]
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {μ : Measure Ω} {ν : Measure I} {ρ : Measure U}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] [IsProbabilityMeasure ρ]
    {P Q : Measure (Path X)} {du : Measure ℝ≥0}
variable {M : X × ℝ → Measure (X × ℝ)}

/-- `M` is the image of the compensated driving marks, `J` the
probability distribution of one finite-rate increment, at the frozen
point. The spatial size of the second increment need not be integrable. -/
structure LevySplit (F : Coefficients X d) (W : Frozen X)
    (M J : X × ℝ → Measure (X × ℝ)) (a : ℝ≥0) : Prop where
  box : BoxCut F.box
  law : ∀ z, IsProbabilityMeasure (J z)
  away : ∀ z, Away (F.K z.1) (M z) (J z) a
  variance : ∀ z, Integrable (fun q => ‖q‖^2) (M z)
  frozen : ∀ z ξ, W.symbol z ξ =
    freq ξ (correctedDrift F.box (M z) (J z) a (F.velocity z.1)) -
      F.diffusion z.1 ξ + ∫ q, expRemainder ξ q ∂M z

theorem LevySplit.total (h : LevySplit F W M J a)
    (hi : ∀ y, Integrable (fun q => min 1 (‖q.1‖^2 + |q.2|)) (F.K y))
    (z : X × ℝ) (ξ : StrongDual ℝ (X × ℝ)) :
    W.symbol z ξ + a * (charFunDual (J z) ξ - 1) = F.symbol z.1 ξ := by
  have := h.law z
  rw [h.frozen]
  exact h.box.regroup (h.away z) (hi z.1) (h.variance z) _ _ ξ

theorem LevySplit.joint (h : LevySplit F W M J a)
    (hi : ∀ y, Integrable (fun q => min 1 (‖q.1‖^2 + |q.2|)) (F.K y)) :
    JointExponent W J a := by
  refine ⟨h.law,?_⟩
  intro z c ξ
  rw [h.total hi,h.total hi,Prod.fst_add,add_zero]

#print axioms LevySplit.total
#print axioms LevySplit.joint

end NonLocalLib.Application.H5Path
