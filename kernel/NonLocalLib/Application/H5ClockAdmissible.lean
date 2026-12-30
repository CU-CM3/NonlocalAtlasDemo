module

public import NonLocalLib.Application.H5ClockRestart
public import NonLocalLib.Application.H5PathTransitionBind
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# H5 · Time-homogeneous transition semigroups on the admissible states

Meerschaert and Straka (2014), Section 4. Starting from an additive
law and a jump system, normalize the lagging transitions on states
with zero age or positive tail mass. The formulas use bounded Borel tests.
-/

@[expose] public section
noncomputable section

namespace NonLocalLib.Application.H5Path
open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal

open H5 H5RoundTwo ProbabilityTheory
variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [MeasurableSpace X] [BorelSpace X] [ProperSpace X] {d : ℕ}
    {A : Action (Phase X)} {F : Coefficients X d}
    {D : Set (Phase X)} {L : Family X} {f : Payoff X} {C s t : ℝ}

variable {K : X → Measure (X × ℝ)} {z : X × ℝ} {du : Measure ℝ≥0}

open scoped Classical
variable {g : admitsAge K → ℝ}

def ageState (K : X → Measure (X × ℝ)) (y : X × ℝ) : admitsAge K :=
  if h : y ∈ admitsAge K then ⟨y,h⟩ else ⟨(y.1,0),le_rfl,Or.inl rfl⟩

omit [NormedSpace ℝ X] [ProperSpace X] [NormedAddCommGroup X] [BorelSpace X] in
theorem ageState_of_mem (hy : z ∈ admitsAge K) : ageState K z = ⟨z,hy⟩ := by
  simp [ageState,hy]

omit [NormedSpace ℝ X] [ProperSpace X] [NormedAddCommGroup X] [BorelSpace X] in
theorem ageState_meas (hm : Marks (clockK K)) : Measurable (ageState K) := by
  apply Measurable.dite (s:=admitsAge K) (f:=fun y => y)
    (g:=fun y => ⟨(y.1.1,0),le_rfl,Or.inl rfl⟩) measurable_id _ (admits_meas hm)
  have hm' : Measurable (fun y : ↥((admitsAge K)ᶜ : Set (X × ℝ)) => y.val) := measurable_subtypeVal
  exact (hm'.fst.prodMk (measurable_const (a:=(0:ℝ)))).subtype_mk

def ageTest (g : admitsAge K → ℝ) : Payoff X := fun x v => g (ageState K (x,v))

def ageLaw (L : Family X) (K : X → Measure (X × ℝ)) (t : ℝ)
    (y : admitsAge K) : Measure (admitsAge K) :=
  (ageDistribution L K t y.1).map (ageState K)

omit [NormedSpace ℝ X] in
theorem ageLaw_prob (hc : Canonical A L) (hl : Measurable L)
    (hm : Marks (clockK K)) (t : ℝ) (y : admitsAge K) :
    IsProbabilityMeasure (ageLaw L K t y) :=
  (Measure.isProbabilityMeasure_map_iff (ageState_meas hm).aemeasurable).mpr
    (ageDistribution_prob hc hl hm t y.2)

omit [NormedSpace ℝ X] in
theorem ageLaw_pay (hc : Canonical A L) (hl : Measurable L)
    (hm : Marks (clockK K)) (t : ℝ) (y : admitsAge K)
    (hg : Measurable g) (hb : ∀ z, |g z| ≤ C) :
    (∫ q, g q ∂ageLaw L K t y) = ageP L K t (ageTest g) y.1.1 y.1.2 := by
  rw [ageLaw,integral_map (ageState_meas hm).aemeasurable hg.aestronglyMeasurable]
  exact ageDistribution_pay hc hl hm t y.2
    (f:=ageTest g) (C:=C) (hg.comp (ageState_meas hm)) (fun _ => hb _)

omit [NormedSpace ℝ X] in
theorem ageLaw_meas (hc : Canonical A L) (hl : Measurable L)
    (hm : Marks (clockK K)) (t : ℝ) : Measurable (ageLaw L K t) := by
  apply test_measure (ageLaw_prob hc hl hm t)
  intro D hd
  have hg : Measurable (D.indicator (1 : admitsAge K → ℝ)) := measurable_one.indicator hd
  have hb : ∀ y, |D.indicator (1 : admitsAge K → ℝ) y| ≤ 1 := by
    intro y
    by_cases hh : y ∈ D <;> simp [hh]
  simp_rw [fun y => ageLaw_pay hc hl hm t y hg hb]
  exact (ageP_meas hc hl hm (f:=ageTest (D.indicator 1)) (hg.comp (ageState_meas hm)) t).comp
    measurable_subtypeVal

#print axioms ageState_of_mem
#print axioms ageState_meas
#print axioms ageLaw_prob
#print axioms ageLaw_pay
#print axioms ageLaw_meas

end NonLocalLib.Application.H5Path

namespace NonLocalLib.Application.H5Path
open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal

open H5 H5RoundTwo ProbabilityTheory
variable {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]

theorem transition_law_ext {μ ν : Measure α} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (h : ∀ g : α → ℝ, Measurable g → (∀ x, |g x| ≤ 1) →
      ∫ x, g x ∂μ = ∫ x, g x ∂ν) : μ = ν := by
  ext D hd
  have hm : Measurable (D.indicator (1 : α → ℝ)) := measurable_one.indicator hd
  have hb : ∀ y, |D.indicator (1 : α → ℝ) y| ≤ 1 := by
    intro y
    by_cases hh : y ∈ D <;> simp [hh]
  have he := h _ hm hb
  rw [integral_indicator_one hd,integral_indicator_one hd] at he
  rw [← ofReal_measureReal (μ:=μ),← ofReal_measureReal (μ:=ν),he]

#print axioms transition_law_ext

end NonLocalLib.Application.H5Path

namespace NonLocalLib.Application.H5Path
open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal

open H5 H5RoundTwo ProbabilityTheory
variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [MeasurableSpace X] [BorelSpace X] [ProperSpace X] {d : ℕ}
    {A : Action (Phase X)} {F : Coefficients X d}
    {D : Set (Phase X)} {L : Family X} {f : Payoff X} {C s t : ℝ}

variable {K : X → Measure (X × ℝ)} {z : X × ℝ} {du : Measure ℝ≥0}

open scoped Classical
variable {g : admitsAge K → ℝ}

omit [NormedSpace ℝ X] in
theorem ageLaw_zero (hc : Canonical A L) (hl : Measurable L) (hm : Marks (clockK K))
    (y : admitsAge K) : ageLaw L K 0 y = Measure.dirac y := by
  have := ageLaw_prob hc hl hm 0 y
  apply transition_law_ext
  intro g hg hb
  rw [ageLaw_pay hc hl hm 0 y hg hb,ageP_zero hc hm _ _ y.2,integral_dirac,
      ageTest,ageState_of_mem y.2]

omit [NormedSpace ℝ X] in
theorem ageLaw_bind (hc : Canonical A L) (ha : Additive A)
    (h : JumpStarts L (filtration L) du (clockK K))
    (hs : 0 ≤ s) (ht : 0 ≤ t) (y : admitsAge K) :
    (ageLaw L K s y).bind (ageLaw L K t) = ageLaw L K (s+t) y := by
  have := ageLaw_prob hc h.meas h.marks s y
  have := ageLaw_prob hc h.meas h.marks (s+t) y
  have hm := ageLaw_meas hc h.meas h.marks t
  have hp := ageLaw_prob hc h.meas h.marks t
  have := mix_prob (μ:=ageLaw L K s y) hm hp
  apply transition_law_ext
  intro g hg hb
  have hf : Measurable (Function.uncurry (ageTest g)) := hg.comp (ageState_meas h.marks)
  have hb' : ∀ z, |Function.uncurry (ageTest g) z| ≤ 1 := fun _ => hb _
  let u := fun z : admitsAge K => ageP L K t (ageTest g) z.1.1 z.1.2
  have hu : Measurable u := (ageP_meas hc h.meas h.marks hf t).comp measurable_subtypeVal
  have hv : ∀ z, |u z| ≤ 1 :=
    fun z => ageP_bound hc ha h.meas h.marks hf hb' ht _ _ z.2.1
  have he : EqOn (Function.uncurry (ageTest u))
      (Function.uncurry (ageP L K t (ageTest g))) (admitsAge K) := by
    intro z hz
    change u (ageState K z) = ageP L K t (ageTest g) z.1 z.2
    rw [ageState_of_mem hz]
  rw [mix_integral hm hp hg hb,ageLaw_pay hc h.meas h.marks _ _ hg hb]
  simp_rw [fun q => ageLaw_pay hc h.meas h.marks t q hg hb]
  exact (ageLaw_pay hc h.meas h.marks s y hu hv).trans
    ((ageP_congr hc h he hs _ _ y.2.1).trans
      (ageP_compose hc ha h hf hb' hs ht _ _ y.2.1))

#print axioms ageLaw_zero
#print axioms ageLaw_bind

end NonLocalLib.Application.H5Path

namespace NonLocalLib.Application.H5Path
open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal

open H5 H5RoundTwo ProbabilityTheory
variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [MeasurableSpace X] [BorelSpace X] [ProperSpace X] {d : ℕ}
    {A : Action (Phase X)} {F : Coefficients X d}
    {D : Set (Phase X)} {L : Family X} {f : Payoff X} {C s t : ℝ}

variable {K : X → Measure (X × ℝ)} {z : X × ℝ} {du : Measure ℝ≥0}

omit [NormedSpace ℝ X] in
theorem move_elapsed (hc : Canonical A L) (ha : Additive A) (s t : ℝ) :
    moveLaw L s t = moveLaw L 0 (t-s) := by
  funext y
  have := hc.move_prob s t y
  have := hc.move_prob 0 (t-s) y
  apply transition_law_ext
  intro g hg _
  rw [← move_apply L _ _ _ hg,← move_apply L _ _ _ hg]
  simp only [transition,residualQ_eq hc ha (onResidual_meas hg),sub_zero]

omit [NormedSpace ℝ X] in
theorem moveLaw_add (hc : Canonical A L) (ha : Additive A) (hl : Measurable L)
    (hs : 0 ≤ s) (ht : 0 ≤ t) (y : X × ℝ≥0) :
    (moveLaw L 0 s y).bind (moveLaw L 0 t) = moveLaw L 0 (s+t) y := by
  have he := (hc.data hl).move_bind hs (le_add_of_nonneg_right ht) y
  rw [move_elapsed hc ha s (s+t),add_sub_cancel_left] at he
  exact he

structure ElapsedLaw {Y : Type*} [MeasurableSpace Y]
    (M : ℝ → Y → Measure Y) : Prop where
  prob : ∀ t, 0 ≤ t → ∀ y, IsProbabilityMeasure (M t y)
  measurable : ∀ t, 0 ≤ t → Measurable (M t)
  now : ∀ y, M 0 y = Measure.dirac y
  add : ∀ s t, 0 ≤ s → 0 ≤ t → ∀ y, (M s y).bind (M t) = M (s+t) y

omit [NormedSpace ℝ X] in
theorem both_elapsed (hc : Canonical A L) (ha : Additive A)
    (h : JumpStarts L (filtration L) du (clockK K)) :
    ElapsedLaw (moveLaw L 0) ∧ ElapsedLaw (ageLaw L K) := by
  have he := hc.data h.meas
  exact ⟨⟨fun _ _ => hc.move_prob 0 _,fun _ _ => he.move_kernel 0 _,
    he.move_diagonal 0,fun _ _ hs ht => moveLaw_add hc ha h.meas hs ht⟩,
    ⟨fun _ _ => ageLaw_prob hc h.meas h.marks _,fun _ _ => ageLaw_meas hc h.meas h.marks _,
      ageLaw_zero hc h.meas h.marks,fun _ _ hs ht => ageLaw_bind hc ha h hs ht⟩⟩

#print axioms move_elapsed
#print axioms moveLaw_add
#print axioms both_elapsed

end NonLocalLib.Application.H5Path

namespace NonLocalLib.Application.H5Path
open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal

open H5 H5RoundTwo ProbabilityTheory
variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [MeasurableSpace X] [BorelSpace X] [ProperSpace X] {d : ℕ}
    {A : Action (Phase X)} {F : Coefficients X d}
    {D : Set (Phase X)} {L : Family X} {f : Payoff X} {C s t : ℝ}

variable {K : X → Measure (X × ℝ)} {z : X × ℝ} {du : Measure ℝ≥0}

/-- All tests are bounded and Borel. Conditioning for the leading law
allows optional times; conditioning for the lagging law is at fixed times. -/
structure Predictions (L : Family X) (K : X → Measure (X × ℝ)) : Prop where
  laws : ElapsedLaw (moveLaw L 0) ∧ ElapsedLaw (ageLaw L K)
  valid : ∀ z s, z.2 ≤ s → ∀ᵐ p ∂L z, pair true s p ∈ admitsAge K
  normalize : ∀ t, 0 ≤ t → ∀ x v, 0 ≤ v →
    (ageP L K t (fun _ _ => 1) x v = 1 ↔ v = 0 ∨ 0 < K x (tail v))
  shifted : ∀ x s t, (L (x,s)).map (fun p => (pair true t p,pair false t p)) =
    (L (x,0)).map (fun p => (pair true (t-s) p,pair false (t-s) p))
  q : ∀ f : Payoff X, Measurable (Function.uncurry f) →
    ∀ C : ℝ, (∀ y, |Function.uncurry f y| ≤ C) →
    ∀ z T, ∀ ho : Optional (full L z) T, ∀ t, 0 ≤ t →
    (L z).completion[later T t f ∘ rawMap (L z) | completeStop (L z) (filtration L z) T ho]
      =ᵐ[(L z).completion] (fun w => Function.uncurry (residualQ L t f)
        (pair false (T (rawMap (L z) w)) (rawMap (L z) w)))
  p : ∀ f : Payoff X, Measurable (Function.uncurry f) →
    ∀ C : ℝ, (∀ y, |Function.uncurry f y| ≤ C) →
    ∀ z s t, z.2 ≤ s → 0 ≤ t →
    (L z).completion[lags true (s+t) f ∘ rawMap (L z) | completeEarly (L z) (filtration L z) s]
      =ᵐ[(L z).completion] (fun w => Function.uncurry (ageP L K t f)
        (pair true s (rawMap (L z) w)))
  split : ∀ f : Payoff X, Measurable (Function.uncurry f) →
    ∀ C : ℝ, (∀ y, |Function.uncurry f y| ≤ C) →
    ∀ t, 0 ≤ t → ∀ x v, 0 < v →
    ageP L K t f x v =
      f x (v+t) * (atAge (K x) v).real (tail (v+t)) +
      ∫ q in tail v \ tail (v+t), fresh L true (v+t-q.2) f (x+q.1) ∂atAge (K x) v

omit [NormedSpace ℝ X] in
-- claim: H5-t4-1@1
/-- The elapsed-time formulas under additivity of the family. -/
theorem predictions_of_additive (hc : Canonical A L) (ha : Additive A)
    (h : JumpStarts L (filtration L) du (clockK K)) :
    Predictions L K := by
  refine ⟨both_elapsed hc ha h,fun _ _ hz => ageP_reached hc h hz,
    fun _ ht => ageP_mass hc ha h ht,hc.joint_law ha,
    fun _ hf _ hb _ _ ho _ ht => residualQ_cond hc h.meas ha hf hb ho ht,
    fun _ hf _ hb _ _ _ hz ht => ageP_cond hc ha h hf hb hz ht,?_⟩
  intro f hf C hb t ht x v hv
  have he := hc.age_formula ha h.meas hf hb K ht hv
    (x:=x) (h.marks.finite (x,0) _ hv)
  rw [hc.lag ha hf,sub_zero] at he
  exact he

#print axioms predictions_of_additive

end NonLocalLib.Application.H5Path
