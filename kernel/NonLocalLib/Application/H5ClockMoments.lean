module

public import NonLocalLib.Application.H5ClockIsometry
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# H5 · Clock correction under matching spatial truncations
-/

@[expose] public section
noncomputable section

namespace NonLocalLib.Application.H5Path
open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal

open H5 H5RoundTwo
variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [MeasurableSpace X] [BorelSpace X] [ProperSpace X] {d : ℕ}
    {A : Action (Phase X)} {F : Coefficients X d}
    {D : Set (Phase X)} {L : Family X} {f : Payoff X} {C s t : ℝ}

open ProbabilityTheory
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {Ω U : Type*} [mΩ : MeasurableSpace Ω] [mU : MeasurableSpace U]
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    {W : Frozen X} {π : (X × ℝ) →L[ℝ] H} {r a : ℝ≥0} {m i : ℕ}
    {z : X × ℝ} {P : Measure (Path X)} {B R δ ε c : ℝ}
variable {M J : X × ℝ → Measure (X × ℝ)} {du : Measure ℝ≥0}
variable {V : Type*} [MeasurableSpace V] {ν : Measure V}
    {n p : ℕ} {e : Axes H n}
    {v : X × ℝ → X × ℝ} {σ : X × ℝ → Fin p → X × ℝ}
    {q : X × ℝ → V → X × ℝ}

/-- An explicit compatibility condition on the mark classes. Outside
this case there can also be a correction of the spatial drift. -/
structure CutAgreement (F : Coefficients X d) (ν : Measure V)
    (q : X × ℝ → V → X × ℝ) (J : X × ℝ → Measure (X × ℝ)) : Prop where
  cut : BoxCut F.box
  small : ∀ z, ∀ᵐ u ∂ν, F.box (q z u) = ((q z u).1,0)
  large : ∀ z, ∀ᵐ u ∂J z, F.box u = 0
  measured : ∀ z, Measurable (q z)

def timeMoment (ν : Measure V) (q : X × ℝ → V → X × ℝ) (z : X × ℝ) :=
  ∫ u, (q z u).2 ∂ν

def mixedFinite (F : Coefficients X d) : Prop :=
  ∀ x, Integrable (fun u => min 1 (‖u.1‖^2 + |u.2|)) (F.K x)

omit [NormedSpace ℝ X] [MeasurableSpace X] [BorelSpace X] [ProperSpace X] in
theorem vertical_offset (z : X × ℝ) :
    z - (z.1,0) = (0,z.2) := by
  ext <;> simp

theorem CutAgreement.first (hc : CutAgreement F ν q J)
    (ha : ∀ z, Away (F.K z.1) (ν.map (q z)) (J z) a) (hi : mixedFinite F)
    (hsq : ∀ z, Integrable (fun u => ‖q z u‖^2) ν) (z : X × ℝ) :
    Integrable (fun u => (q z u).2) ν := by
  have h2 : Integrable (fun u => ‖u‖^2) (ν.map (q z)) :=
    (integrable_map_measure (by fun_prop) (hc.measured z).aemeasurable).mpr (hsq z)
  have hj := hc.cut.offset_int (ha z) (hi _) h2
  have h := (integrable_map_measure hj.aestronglyMeasurable
    (hc.measured z).aemeasurable).mp hj
  refine h.snd.congr ?_
  filter_upwards [hc.small z] with u hu
  simp only [Function.comp_apply,hu,vertical_offset]

theorem CutAgreement.form (hc : CutAgreement F ν q J)
    (z : X × ℝ) (a : ℝ≥0) :
    adjusted F ν q J a z = F.velocity z.1 + timeMoment ν q z • ((0,1) : X × ℝ) := by
  have hj : (∫ u, F.box u ∂J z) = 0 := (integral_congr_ae (hc.large z)).trans (integral_zero _ _)
  rw [adjusted,correctedDrift, hj, smul_zero,sub_zero,integral_map (f:=fun u => u-F.box u)
    (hc.measured z).aemeasurable (measurable_id.sub hc.cut.measured).aestronglyMeasurable]
  congr 1
  rw [timeMoment,← integral_smul_const]
  refine integral_congr_ae ?_
  filter_upwards [hc.small z] with u hu
  rw [hu,vertical_offset]
  ext <;> simp

#print axioms vertical_offset
#print axioms CutAgreement.first
#print axioms CutAgreement.form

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
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {Ω U : Type*} [mΩ : MeasurableSpace Ω] [mU : MeasurableSpace U]
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    {W : Frozen X} {π : (X × ℝ) →L[ℝ] H} {r a : ℝ≥0} {m i : ℕ}
    {z : X × ℝ} {P : Measure (Path X)} {B R δ ε c : ℝ}
variable {M J : X × ℝ → Measure (X × ℝ)} {du : Measure ℝ≥0}
variable {V : Type*} [MeasurableSpace V] {ν : Measure V}
    {n p : ℕ} {e : Axes H n}
    {v : X × ℝ → X × ℝ} {σ : X × ℝ → Fin p → X × ℝ}
    {q : X × ℝ → V → X × ℝ}

omit [CompleteSpace H] in
theorem CutAgreement.difference (hc : CutAgreement F ν q J) (π : X × ℝ →L[ℝ] H)
    (a : ℝ≥0) (x y : X × ℝ) :
    π (adjusted F ν q J a x - adjusted F ν q J a y) =
      π (F.velocity x.1 - F.velocity y.1) +
        (timeMoment ν q x - timeMoment ν q y) • π (0,1) := by
  rw [hc.form x a,hc.form y a,add_sub_add_comm,← sub_smul,map_add,map_smul]

omit [CompleteSpace H] in
theorem CutAgreement.sufficient (hc : CutAgreement F ν q J) (a : ℝ≥0)
    (hb : ∀ x y : X × ℝ, ‖π (F.velocity x.1-F.velocity y.1)‖ ≤ B*‖x-y‖)
    (ht : ∀ x y, |timeMoment ν q x - timeMoment ν q y| ≤ R*‖x-y‖)
    (x y : X × ℝ) :
    ‖π (adjusted F ν q J a x - adjusted F ν q J a y)‖ ≤
      (B + R*‖π (0,1)‖)*‖x-y‖ := by
  rw [hc.difference,add_mul,mul_right_comm R]
  refine (norm_add_le _ _).trans (add_le_add (hb _ _) ?_)
  rw [norm_smul,Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_right (ht x y) (norm_nonneg _)

omit [CompleteSpace H] in
theorem CutAgreement.necessary (hc : CutAgreement F ν q J)
    (hπ : ∀ x, ‖x‖ ≤ ‖π x‖)
    (hb : ∀ x y : X × ℝ, ‖π (F.velocity x.1-F.velocity y.1)‖ ≤ B*‖x-y‖)
    (ht : ∀ x y, ‖π (adjusted F ν q J a x - adjusted F ν q J a y)‖ ≤ C*‖x-y‖)
    (x y : X × ℝ) :
    |timeMoment ν q x - timeMoment ν q y| ≤ (C+B)*‖x-y‖ := by
  have h₁ : 1 ≤ ‖π (0,1)‖ := by simpa [Prod.norm_def] using hπ (0,1)
  have h₂ := norm_sub_le (π (adjusted F ν q J a x - adjusted F ν q J a y))
    (π (F.velocity x.1 - F.velocity y.1))
  have h₃ := h₂.trans (add_le_add (ht _ _) (hb _ _))
  rw [hc.difference,add_sub_cancel_left,norm_smul,Real.norm_eq_abs] at h₃
  rw [add_mul]
  exact (le_mul_of_one_le_right (abs_nonneg _) h₁).trans h₃

#print axioms CutAgreement.difference
#print axioms CutAgreement.sufficient
#print axioms CutAgreement.necessary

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
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {Ω U : Type*} [mΩ : MeasurableSpace Ω] [mU : MeasurableSpace U]
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    {W : Frozen X} {π : (X × ℝ) →L[ℝ] H} {r a : ℝ≥0} {m i : ℕ}
    {z : X × ℝ} {P : Measure (Path X)} {B R δ ε c : ℝ}
variable {M J : X × ℝ → Measure (X × ℝ)} {du : Measure ℝ≥0}
variable {V : Type*} [MeasurableSpace V] {ν : Measure V}
    {n p : ℕ} {e : Axes H n}
    {v : X × ℝ → X × ℝ} {σ : X × ℝ → Fin p → X × ℝ}
    {q : X × ℝ → V → X × ℝ}

omit [CompleteSpace H] in
theorem mark_difference_int (h : LipschitzNoise ν π v σ q C) (x y : X × ℝ) :
    Integrable (fun u => ‖π (q x u - q y u)‖^2) ν := by
  have hm := (h.measurable x).sub (h.measurable y)
  have hi := h.difference x y
  refine (hi.const_mul (‖π‖^2)).mono' ?_ ?_
  · exact ((π.continuous.norm.measurable.comp hm).pow_const 2).aestronglyMeasurable
  filter_upwards with u
  rw [Real.norm_of_nonneg (sq_nonneg _),← mul_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) (π.le_opNorm _) 2

theorem scalar_moment_bound [IsFiniteMeasure ν]
    {f g : V → ℝ} (hf : Integrable f ν) (hg : Integrable g ν)
    {b : V → ℝ} (hb : Integrable (fun u => b u ^ 2) ν)
    (h : ∀ u, |f u-g u| ≤ b u) (hd : 0 < δ)
    (hc : (∫ u, b u ^ 2 ∂ν) ≤ C * δ^2) :
    |(∫ u, f u ∂ν) - (∫ u, g u ∂ν)| ≤ (ν.real univ + C)*δ := by
  rw [← integral_sub hf hg,← Real.norm_eq_abs]
  apply le_of_mul_le_mul_left _ hd
  have h₁ := mul_le_mul_of_nonneg_left
    (norm_integral_le_integral_norm (μ:=ν) (fun u => f u-g u)) hd.le
  refine h₁.trans ?_
  rw [← integral_const_mul]
  have aux : ∀ u, δ*‖f u-g u‖ ≤ δ^2 + b u ^ 2 := by
    intro u
    rw [Real.norm_eq_abs]
    nlinarith [mul_le_mul_of_nonneg_left (h u) hd.le, sq_nonneg (δ-b u),sq_nonneg (b u)]
  have h₂ := integral_mono ((hf.sub hg).norm.const_mul δ) ((integrable_const _).add hb) aux
  simp only [Pi.add_apply,Pi.sub_apply] at h₂
  rw [integral_add (integrable_const _) hb,integral_const,smul_eq_mul] at h₂
  exact h₂.trans (by linarith)

omit [CompleteSpace H] in
theorem timeMoment_finite [IsFiniteMeasure ν] (h : LipschitzNoise ν π v σ q C)
    (hπ : ∀ x, ‖x‖ ≤ ‖π x‖) (ht : ∀ z, Integrable (fun u => (q z u).2) ν)
    (x y : X × ℝ) :
    |timeMoment ν q x - timeMoment ν q y| ≤ (ν.real univ+C)*‖x-y‖ := by
  by_cases hxy : x = y
  · simp [hxy]
  have he : (∫ u, ‖π (q x u-q y u)‖^2 ∂ν) ≤ C*‖x-y‖^2 :=
    (le_add_of_nonneg_left (Finset.sum_nonneg (fun _ _ => sq_nonneg _))).trans (h.energy x y)
  refine scalar_moment_bound (b:=fun u => ‖π (q x u-q y u)‖) (ht x) (ht y)
    (mark_difference_int h x y) ?_ (norm_pos_iff.mpr (sub_ne_zero.mpr hxy)) he
  intro u
  apply le_trans _ (hπ _)
  rw [Prod.norm_def]
  exact le_max_right _ _

#print axioms mark_difference_int
#print axioms scalar_moment_bound
#print axioms timeMoment_finite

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
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {Ω U : Type*} [mΩ : MeasurableSpace Ω] [mU : MeasurableSpace U]
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    {W : Frozen X} {π : (X × ℝ) →L[ℝ] H} {r a : ℝ≥0} {m i : ℕ}
    {z : X × ℝ} {P : Measure (Path X)} {B R δ ε c : ℝ}
variable {M J : X × ℝ → Measure (X × ℝ)} {du : Measure ℝ≥0}
variable {V : Type*} [MeasurableSpace V] {ν : Measure V}
    {n p : ℕ} {e : Axes H n}
    {v : X × ℝ → X × ℝ} {σ : X × ℝ → Fin p → X × ℝ}
    {q : X × ℝ → V → X × ℝ}

omit [NormedSpace ℝ X] [ProperSpace X] [MeasurableSpace X] [BorelSpace X] in
theorem scalar_moment_envelope {q : X × ℝ → V → X × ℝ} {f : V → ℝ} (hf : Integrable f ν)
    (ht : ∀ z, Integrable (fun u => (q z u).2) ν)
    (he : ∀ x y, ∀ᵐ u ∂ν, |(q x u).2-(q y u).2| ≤ f u*‖x-y‖) (x y : X × ℝ) :
    |timeMoment ν q x-timeMoment ν q y| ≤ (∫ u, f u ∂ν) * ‖x-y‖ := by
  rw [timeMoment,timeMoment,← integral_sub (ht x) (ht y),← Real.norm_eq_abs,← integral_mul_const]
  refine (norm_integral_le_integral_norm _).trans ?_
  refine integral_mono_ae (((ht x).sub (ht y)).norm) (hf.mul_const _) ?_
  filter_upwards [he x y] with u hu
  exact hu

omit [CompleteSpace H] in
theorem CutAgreement.criterion (hc : CutAgreement F ν q J)
    (hπ : ∀ x, ‖x‖ ≤ ‖π x‖)
    (h : LipschitzNoise ν π (fun x => F.velocity x.1) σ q C) (a : ℝ≥0) :
    (∃ B, LipschitzNoise ν π (adjusted F ν q J a) σ q B) ↔
    (∃ B, ∀ x y, |timeMoment ν q x - timeMoment ν q y| ≤ B*‖x-y‖) := by
  constructor
  · rintro ⟨B,hB⟩
    exact ⟨B+C,hc.necessary hπ h.drift hB.drift⟩
  rintro ⟨B,hB⟩
  let K := C + B*‖π (0,1)‖
  refine ⟨max C K, h.positive.trans (le_max_left _ _),?_,h.measurable,h.square,?_⟩
  · intro x y
    exact (hc.sufficient a h.drift hB x y).trans
      (mul_le_mul_of_nonneg_right (le_max_right C K) (norm_nonneg _))
  intro x y
  exact (h.energy x y).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (sq_nonneg _))

/-- Conditions on the printed drift and the mark representation are
kept distinct from conditions on the compensated drift. -/
structure MarkData (F : Coefficients X d) (ν : Measure V)
    (π : X × ℝ →L[ℝ] H) (σ : X × ℝ → Fin p → X × ℝ) (q : X × ℝ → V → X × ℝ)
    (J : X × ℝ → Measure (X × ℝ)) (a : ℝ≥0) (C : ℝ) : Prop where
  agreement : CutAgreement F ν q J
  law : ∀ z, IsProbabilityMeasure (J z)
  images : ∀ z, Away (F.K z.1) (ν.map (q z)) (J z) a
  covariance : ∀ z ξ, ((varForm (σ z) ξ/2:ℝ):ℂ) = F.diffusion z.1 ξ
  raw : LipschitzNoise ν π (fun x => F.velocity x.1) σ q C

omit [CompleteSpace H] in
theorem MarkData.realized (hd : MarkData F ν π σ q J a C)
    (hi : mixedFinite F) (hπ : ∀ x, ‖x‖ ≤ ‖π x‖)
    (hr : IsFiniteMeasure ν ∨ ∃ f, Integrable f ν ∧
      ∀ x y, ∀ᵐ u ∂ν, |(q x u).2-(q y u).2| ≤ f u*‖x-y‖) :
    ∃ B, Realizes F ν π (adjusted F ν q J a) σ q J a B := by
  have ht := hd.agreement.first hd.images hi hd.raw.square
  obtain ⟨B,hB⟩ := (hd.agreement.criterion hπ hd.raw a).mpr (by
    rcases hr with hfin|⟨f,hf,he⟩
    · exact ⟨_,timeMoment_finite hd.raw hπ ht⟩
    exact ⟨_,scalar_moment_envelope hf ht he⟩)
  exact ⟨B, hd.agreement.cut,hd.law,hd.images,rfl,hd.covariance,hB⟩

#print axioms scalar_moment_envelope
#print axioms CutAgreement.criterion
#print axioms MarkData.realized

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
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {Ω U : Type*} [mΩ : MeasurableSpace Ω] [mU : MeasurableSpace U]
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    {W : Frozen X} {π : (X × ℝ) →L[ℝ] H} {r a : ℝ≥0} {m i : ℕ}
    {z : X × ℝ} {P : Measure (Path X)} {B R δ ε c : ℝ}
variable {M J : X × ℝ → Measure (X × ℝ)} {du : Measure ℝ≥0}
variable {V : Type*} [MeasurableSpace V] {ν : Measure V}
    {n p : ℕ} {e : Axes H n}
    {v : X × ℝ → X × ℝ} {σ : X × ℝ → Fin p → X × ℝ}
    {q : X × ℝ → V → X × ℝ}

-- claim: H5-t4-1@1
/-- This conditional sufficient criterion distinguishes the bounded clock
moment in (2.6) from a bound on the variation of that moment. The
finite driving intensity alternative concerns the compensated marks.
The finite-rate exterior term requires no second moment. -/
theorem predictions_of_marks [SFinite du]
    (hr : MarkData F ν π σ q J a C)
    (hb : IsFiniteMeasure ν ∨ ∃ f, Integrable f ν ∧
      ∀ x y, ∀ᵐ u ∂ν, |(q x u).2-(q y u).2| ≤ f u*‖x-y‖)
    (hc : Canonical A L)
    (hl : Measurable L) (hs : PointTests A F)
    (hπ : ∀ u, ‖u‖ ≤ ‖π u‖) (e : Axes H n)
    (hS : ∀ y, Nonempty (IntegralSolution μ U ν π (adjusted F ν q J a) σ q a y (L y)))
    (hm : ∀ s, MeasurableSet s → Measurable fun y => F.K y s)
    (hi : ∀ y, Integrable (fun q => min 1 (‖q.1‖^2 + |q.2|)) (F.K y))
    (hj : ∀ z Z, MeasurableSet[predictable (filtration L z)] Z →
      LevySystem (L z) du (clockK F.K) Z) : Predictions L F.K := by
  obtain ⟨B,hB⟩ := hr.realized hi hπ hb
  exact predictions_of_isometry hB hc hl hs hπ e hS hm hi hj

#print axioms predictions_of_marks

end NonLocalLib.Application.H5Path
