module

public import NonLocalLib.Application.H5ClockTruncation
public import NonLocalLib.Application.H5PathLawLagging
public import NonLocalLib.Application.H5PathLawLeading
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# H5 · Conditional time evolution and admissible ages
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

/-- Equation (4.1). -/
def residualQ (L : Family X) (t : ℝ) : Payoff X → Payoff X := H5.leading (fresh L false) t
/-- Equation (4.2), using the unsplit conditional integral. -/
def ageP (L : Family X) (K : X → Measure (X × ℝ)) (t : ℝ) : Payoff X → Payoff X :=
  lagging K (fresh L true) t

omit [NormedSpace ℝ X] in
theorem residualQ_eq (hc : Canonical A L) (ha : Additive A)
    (hf : Measurable (Function.uncurry f)) (s t : ℝ) :
    residual (start L false) s t f = residualQ L (t-s) f :=
  funext fun x => funext fun r => hc.residual ha hf s t x r

omit [NormedSpace ℝ X] in
theorem ageP_eq (hc : Canonical A L) (ha : Additive A)
    (hf : Measurable (Function.uncurry f)) (s t : ℝ) :
    advance (clockK K) L s t f = ageP L K (t-s) f :=
  funext fun x => funext fun v => hc.lag ha hf K s t x v

omit [NormedSpace ℝ X] in
theorem ageP_meas (hc : Canonical A L) (hl : Measurable L)
    (hm : Marks (clockK K)) (hf : Measurable (Function.uncurry f)) (t : ℝ) :
    Measurable (Function.uncurry (ageP L K t f)) := by
  let g : Probe X := fun q => reward (fresh L true) f q.1.1 (0-q.1.2+t) q.2
  have hg : Measurable g := by
    have htime : Measurable (fun y : (X × ℝ) × (X × ℝ) => 0-y.1.2+t) :=
      (measurable_const.sub measurable_fst.snd).add_const _
    apply Measurable.ite (measurableSet_lt measurable_snd.snd htime)
    · exact (hc.measurable_fresh hl hf true).comp
        ((measurable_fst.fst.add measurable_snd.fst).prodMk (htime.sub measurable_snd.snd))
    exact hf.comp (measurable_fst.fst.prodMk htime)
  have he : Function.uncurry (ageP L K t f) = fun z : X × ℝ =>
      if z.2 = 0 then fresh L true t f z.1 else mean (clockK K) 0 g (z.1,-z.2) := by
    funext z
    simp only [Function.uncurry,ageP,lagging,mean,weight,sumAt,zero_sub,neg_neg,g,clockK]
  rw [he]
  exact Measurable.ite (measurableSet_eq_fun measurable_snd measurable_const)
    ((hc.measurable_fresh hl hf true).comp (measurable_fst.prodMk (measurable_const (a:=t))))
    ((hm.meas_mean 0 hg).comp (measurable_fst.prodMk measurable_snd.neg))

#print axioms residualQ_eq
#print axioms ageP_eq
#print axioms ageP_meas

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
theorem residualQ_compose (hc : Canonical A L) (hl : Measurable L) (ha : Additive A)
    (hf : Measurable (Function.uncurry f)) (hb : ∀ z, |Function.uncurry f z| ≤ C)
    (hs : 0 ≤ s) (ht : 0 ≤ t) (x : X) (r : ℝ) (hr : 0 ≤ r) :
    residualQ L (s+t) (fun _ _ => 1) x r = 1 ∧
    residualQ L s (residualQ L t f) x r = residualQ L (s+t) f x r := by
  have hst : s ≤ s+t := le_add_of_nonneg_right ht
  have h := (hc.stopped_data hl).residual hc hf hb hs hst x hr
  have hme := (hc.data hl).residual_meas hf s (s+t)
  have ho : Measurable (Function.uncurry (fun _ : X => fun _ : ℝ => (1 : ℝ))) := measurable_const
  rw [residualQ_eq hc ha ho,residualQ_eq hc ha hme,residualQ_eq hc ha hf s,
    residualQ_eq hc ha hf 0,sub_zero,sub_zero,add_sub_cancel_left] at h
  exact h

omit [NormedSpace ℝ X] in
theorem ageP_compose (hc : Canonical A L) (ha : Additive A)
    (h : JumpStarts L (filtration L) du (clockK K))
    (hf : Measurable (Function.uncurry f)) (hb : ∀ z, |Function.uncurry f z| ≤ C)
    (hs : 0 ≤ s) (ht : 0 ≤ t) (x : X) (v : ℝ) (hv : 0 ≤ v) :
    ageP L K s (ageP L K t f) x v = ageP L K (s+t) f x v := by
  have hh := h.compose hc hs (le_add_of_nonneg_right ht) hf hb x hv
  rw [ageP_eq hc ha hf s (s+t),add_sub_cancel_left,
    ageP_eq hc ha (ageP_meas hc h.meas h.marks hf t),ageP_eq hc ha hf,sub_zero,sub_zero] at hh
  exact hh

omit [NormedSpace ℝ X] in
theorem ageP_mass (hc : Canonical A L) (ha : Additive A)
    (h : JumpStarts L (filtration L) du (clockK K))
    (ht : 0 ≤ t) (x : X) (v : ℝ) (hv : 0 ≤ v) :
    ageP L K t (fun _ _ => 1) x v = 1 ↔ v = 0 ∨ 0 < K x (tail v) := by
  have ho : Measurable (Function.uncurry (fun _ : X => fun _ : ℝ => (1 : ℝ))) := measurable_const
  have hh := h.ones hc ht x hv
  rw [ageP_eq hc ha ho,sub_zero] at hh
  exact hh

#print axioms residualQ_compose
#print axioms ageP_compose
#print axioms ageP_mass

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
theorem residualQ_cond (hc : Canonical A L) (hl : Measurable L) (ha : Additive A)
    (hf : Measurable (Function.uncurry f)) (hb : ∀ z, |Function.uncurry f z| ≤ C)
    {T : Path X → ℝ} (ho : Optional (full L z) T) (ht : 0 ≤ t) :
    (L z).completion[later T t f ∘ rawMap (L z) | completeStop (L z) (filtration L z) T ho]
      =ᵐ[(L z).completion] (fun q => Function.uncurry (residualQ L t f)
        (pair false (T (rawMap (L z) q)) (rawMap (L z) q))) := by
  have he := (leading31 hc hl ho hf hb ht).2.2.1
  apply he.trans
  apply Eventually.of_forall
  intro q
  rw [Function.comp_apply,predict,residualQ_eq hc ha hf,add_sub_cancel_left]

omit [NormedSpace ℝ X] in
theorem ageP_cond (hc : Canonical A L) (ha : Additive A)
    (h : JumpStarts L (filtration L) du (clockK K))
    (hf : Measurable (Function.uncurry f)) (hb : ∀ z, |Function.uncurry f z| ≤ C)
    (hz : z.2 ≤ s) (ht : 0 ≤ t) :
    (L z).completion[lags true (s+t) f ∘ rawMap (L z) | completeEarly (L z) (filtration L z) s]
      =ᵐ[(L z).completion] (fun q => Function.uncurry (ageP L K t f)
        (pair true s (rawMap (L z) q))) := by
  have he := h.completed hc hz (le_add_of_nonneg_right ht) hf hb
  rw [ageP_eq hc ha hf s (s+t),add_sub_cancel_left] at he
  exact he

omit [NormedSpace ℝ X] in
theorem ageP_support (hc : Canonical A L)
    (h : JumpStarts L (filtration L) du (clockK K)) (hz : z.2 ≤ s) :
    ∀ᵐ p ∂L z, (pair true s p).2 = 0 ∨
      0 < K (pair true s p).1 (tail (pair true s p).2) :=
  h.support hc hz

omit [NormedSpace ℝ X] in
theorem clock_jumps [SFinite du] (hc : Canonical A L) (hl : Measurable L)
    (hm : ∀ s, MeasurableSet s → Measurable fun y => K y s)
    (hi : ∀ y, Integrable (fun q => min 1 (‖q.1‖^2 + |q.2|)) (K y))
    (hj : ∀ z Z, MeasurableSet[predictable (filtration L z)] Z →
      LevySystem (L z) du (clockK K) Z) : JumpStarts L (filtration L) du (clockK K) := by
  refine ⟨hc.stopped_data hl,clock_marks hm hi,?_⟩
  intro z Z hZ
  have := (hc.laws z).prob
  exact (hj z Z hZ).compensates

#print axioms residualQ_cond
#print axioms ageP_cond
#print axioms ageP_support
#print axioms clock_jumps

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

def admitsAge (K : X → Measure (X × ℝ)) : Set (X × ℝ) :=
  {y | 0 ≤ y.2 ∧ (y.2 = 0 ∨ 0 < K y.1 (tail y.2))}

omit [NormedSpace ℝ X] [BorelSpace X] [ProperSpace X] [NormedAddCommGroup X] in
theorem admits_meas (hm : Marks (clockK K)) : MeasurableSet (admitsAge K) := by
  have h : Measurable (fun z : X × ℝ => (K z.1).real (tail z.2)) := by
    have he := (hm.meas_weight 0).comp
      (show Measurable (fun z : X × ℝ => (z.1,-z.2)) from
        measurable_fst.prodMk measurable_snd.neg)
    simpa only [Function.comp_def,weight,clockK,zero_sub,neg_neg] using he
  let S := {z : X × ℝ | 0 < (K z.1).real (tail z.2)}
  have he : admitsAge K = {z : X × ℝ | 0 ≤ z.2} ∩ ({z | z.2 = 0} ∪ S) := by
    ext y
    simp only [admitsAge,mem_ofPred_eq,mem_inter_iff,mem_union,S]
    by_cases hy : y.2 ≤ 0
    · rcases hy.eq_or_lt with e|e
      · simp [e]
      simp [not_le.mpr e]
    have hp := lt_of_not_ge hy
    have hf : K y.1 (tail y.2) ≠ ∞ := hm.finite y y.2 hp
    simp [measureReal_def,ENNReal.toReal_pos_iff,lt_top_iff_ne_top.mpr hf]
  rw [he]
  exact (measurableSet_le measurable_const measurable_snd).inter
    ((measurableSet_eq_fun measurable_snd measurable_const).union
      (measurableSet_lt measurable_const h))

omit [NormedSpace ℝ X] in
theorem ageP_reached (hc : Canonical A L)
    (h : JumpStarts L (filtration L) du (clockK K)) (hz : z.2 ≤ s) :
    ∀ᵐ p ∂L z, pair true s p ∈ admitsAge K := by
  filter_upwards [ageP_support hc h hz,hc.regular z,(hc.laws z).initial] with p h₀ hp hi
  exact ⟨sub_nonneg.mpr (hp.last_le ((congrArg Prod.snd hi).le.trans hz)),h₀⟩

omit [NormedSpace ℝ X] in
theorem ageP_congr (hc : Canonical A L)
    (h : JumpStarts L (filtration L) du (clockK K)) {g : Payoff X}
    (he : EqOn (Function.uncurry f) (Function.uncurry g) (admitsAge K))
    (ht : 0 ≤ t) (x : X) (v : ℝ) (hv : 0 ≤ v) :
    ageP L K t f x v = ageP L K t g x v := by
  have hh (a : ℝ) (ha : 0 ≤ a) (y : X) : fresh L true a f y = fresh L true a g y := by
    apply integral_congr_ae
    exact (ageP_reached hc h (z:=(y,0)) ha).mono fun _ hm => he hm
  simp only [ageP,lagging]
  split
  · exact hh t ht x
  congr 1
  apply integral_congr_ae
  have hs : ∀ᵐ q ∂K x, v+t ≤ q.2 → 0 < K x (tail (v+t)) := by
    by_cases hk : K x (tail (v+t)) = 0
    · exact (show ∀ᵐ q ∂K x, ¬ v+t ≤ q.2 by rw [ae_iff]; simpa [tail] using hk).mono fun _ e hq => (e hq).elim
    exact Eventually.of_forall fun _ _ => pos_iff_ne_zero.mpr hk
  filter_upwards [ae_restrict_of_ae hs] with q hq
  rw [reward,reward]
  split
  · next hu => exact hh _ (sub_nonneg.mpr hu.le) _
  · next hu => exact he (x:=(x,v+t)) ⟨add_nonneg hv ht,Or.inr (hq (le_of_not_gt hu))⟩

#print axioms admits_meas
#print axioms ageP_reached
#print axioms ageP_congr

end NonLocalLib.Application.H5Path
