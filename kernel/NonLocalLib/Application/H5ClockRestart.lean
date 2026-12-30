module

public import NonLocalLib.Application.H5ClockElapsed
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Probability.Kernel.Composition.IntegralCompProd
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# H5 · The probability law of a restart after a holding interval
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

omit [NormedSpace ℝ X] [BorelSpace X] [ProperSpace X] in
theorem ageP_zero (hc : Canonical A L) (hm : Marks (clockK K))
    (x : X) (v : ℝ) (hv : (x,v) ∈ admitsAge K) (f : Payoff X) :
    ageP L K 0 f x v = f x v := by
  change 0 ≤ v ∧ (v = 0 ∨ 0 < K x (tail v)) at hv
  rw [ageP,lagging]
  split
  · next he => rw [he]; exact hc.fresh_age _ _ _
  · next he =>
      have hp := lt_of_le_of_ne hv.1 (Ne.symm he)
      have hk : K x (tail v) ≠ ∞ := hm.finite (x,0) v hp
      have ht : (K x).real (tail v) ≠ 0 := (ENNReal.toReal_pos
        (hv.2.resolve_left he).ne' hk).ne'
      have heq : (∫ q in tail v, reward (fresh L true) f x (v+0) q ∂K x) =
          ∫ _q in tail v, f x v ∂K x := by
        apply integral_congr_ae
        filter_upwards [ae_restrict_mem (μ:=K x) (tail_measurable v)] with q hq
        have hn : v ≤ q.2 := hq
        simp [reward,not_lt.mpr hn]
      rw [heq,setIntegral_const,smul_eq_mul,mul_div_cancel_left₀ _ ht]

omit [NormedSpace ℝ X] in
theorem ageP_bound (hc : Canonical A L) (ha : Additive A)
    (hl : Measurable L) (hm : Marks (clockK K))
    (hf : Measurable (Function.uncurry f)) (hb : ∀ z, |Function.uncurry f z| ≤ C)
    (ht : 0 ≤ t) (x : X) (v : ℝ) (hv : 0 ≤ v) :
    |ageP L K t f x v| ≤ C := by
  have he := (hc.age_operator hl hm ht hf hb).2 (x,⟨v,hv⟩)
  rw [ageP_eq hc ha hf,sub_zero] at he
  exact he

#print axioms ageP_zero
#print axioms ageP_bound

end NonLocalLib.Application.H5Path

namespace NonLocalLib.Application.H5Path
open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal

open H5 H5RoundTwo ProbabilityTheory
variable {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]

variable {μ : Measure α} {ν : α → Measure β}

theorem mix_prob [IsProbabilityMeasure μ] (hm : Measurable ν)
    (hp : ∀ x, IsProbabilityMeasure (ν x)) : IsProbabilityMeasure (μ.bind ν) := by
  constructor
  rw [Measure.bind_apply MeasurableSet.univ hm.aemeasurable]
  simp

theorem mix_integral [IsProbabilityMeasure μ] (hm : Measurable ν)
    (hp : ∀ x, IsProbabilityMeasure (ν x))
    {g : β → ℝ} {C : ℝ} (hg : Measurable g) (hb : ∀ y, |g y| ≤ C) :
    ∫ y, g y ∂μ.bind ν = ∫ x, ∫ y, g y ∂ν x ∂μ := by
  let κ := Kernel.const Unit μ
  let η : Kernel α β := ⟨ν,hm⟩
  have := mix_prob (μ:=μ) hm hp
  have hi : Integrable g (μ.bind ν) :=
    (integrable_const C).mono' hg.aestronglyMeasurable
      (Eventually.of_forall fun q => (Real.norm_eq_abs _).le.trans (hb q))
  exact Kernel.integral_comp (a:=()) (κ:=κ) (η:=η) hi

theorem test_measure {σ : α → Measure β} (h : ∀ x, IsProbabilityMeasure (σ x))
    (ht : ∀ s, MeasurableSet s →
      Measurable fun x => ∫ y, s.indicator (1 : β → ℝ) y ∂σ x) :
    Measurable σ := by
  apply Measure.measurable_of_measurable_coe
  intro s hs
  have he := (ht s hs).ennreal_ofReal
  have ha (x : α) : ENNReal.ofReal ((σ x).real s) = σ x s := by
    have := h x
    rw [ofReal_measureReal]
  simp only [integral_indicator_one hs,ha] at he
  exact he

#print axioms mix_prob
#print axioms mix_integral
#print axioms test_measure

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

def born (L : Family X) (z : X × ℝ) : Measure (X × ℝ) :=
  (L (z.1,0)).map (pair true z.2)

omit [NormedSpace ℝ X] in
theorem born_prob (hc : Canonical A L) (z : X × ℝ) :
    IsProbabilityMeasure (born L z) :=
  (Measure.isProbabilityMeasure_map_iff (pair_at true z.2).aemeasurable).mpr (hc.laws _).prob

omit [NormedSpace ℝ X] in
theorem born_integral (hf : Measurable (Function.uncurry f)) (z : X × ℝ) :
    (∫ q, Function.uncurry f q ∂born L z) = fresh L true z.2 f z.1 := by
  rw [born,integral_map (pair_at true z.2).aemeasurable hf.aestronglyMeasurable]
  rfl

omit [NormedSpace ℝ X] in
theorem born_meas (hc : Canonical A L) (hl : Measurable L) : Measurable (born L) := by
  apply test_measure (born_prob hc)
  intro D hd
  let g := Function.curry (D.indicator (1 : X × ℝ → ℝ))
  have hg : Measurable (Function.uncurry g) := measurable_one.indicator hd
  change Measurable (fun z => ∫ y, Function.uncurry g y ∂born L z)
  simp_rw [born_integral hg]
  exact hc.measurable_fresh hl hg true

def afterWait (L : Family X) (x : X) (u : ℝ) (q : X × ℝ) :=
  if q.2 < u then born L (x+q.1,u-q.2) else Measure.dirac (x,u)

omit [NormedSpace ℝ X] in
theorem afterWait_prob (hc : Canonical A L) (x : X) (u : ℝ) (q : X × ℝ) :
    IsProbabilityMeasure (afterWait L x u q) := by
  rw [afterWait]
  split
  · exact born_prob hc _
  infer_instance

omit [NormedSpace ℝ X] in
theorem afterWait_meas (hc : Canonical A L) (hl : Measurable L) (x : X) (u : ℝ) :
    Measurable (afterWait L x u) :=
  Measurable.ite (measurableSet_lt measurable_snd measurable_const)
    ((born_meas hc hl).comp ((measurable_const.add measurable_fst).prodMk
      (measurable_const.sub measurable_snd))) measurable_const

omit [NormedSpace ℝ X] in
theorem afterWait_integral (hf : Measurable (Function.uncurry f))
    (x : X) (u : ℝ) (q : X × ℝ) :
    (∫ y, Function.uncurry f y ∂afterWait L x u q) = reward (fresh L true) f x u q := by
  rw [afterWait,reward]
  split
  · exact born_integral hf _
  rw [integral_dirac]
  rfl

#print axioms born_prob
#print axioms born_integral
#print axioms born_meas
#print axioms afterWait_prob
#print axioms afterWait_meas
#print axioms afterWait_integral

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

def ageDistribution (L : Family X) (K : X → Measure (X × ℝ)) (t : ℝ)
    (y : X × ℝ) : Measure (X × ℝ) :=
  if y.2 = 0 then born L (y.1,t) else
    (atAge (K y.1) y.2).bind (afterWait L y.1 (y.2 + t))

omit [NormedSpace ℝ X] [BorelSpace X] [ProperSpace X] in
theorem admissible_tail (hm : Marks (clockK K))
    (hy : z ∈ admitsAge K) (hv : z.2 ≠ 0) :
    IsProbabilityMeasure (atAge (K z.1) z.2) := by
  constructor
  rw [atAge_total (M:=K z.1) hv (hm.finite z z.2 (lt_of_le_of_ne hy.1 (Ne.symm hv))),
    ite_eq_right (hy.2.resolve_left hv).ne']

omit [NormedSpace ℝ X] in
theorem ageDistribution_prob (hc : Canonical A L) (hl : Measurable L)
    (hm : Marks (clockK K)) (t : ℝ) (hy : z ∈ admitsAge K) :
    IsProbabilityMeasure (ageDistribution L K t z) := by
  rw [ageDistribution]
  split
  · exact born_prob hc _
  · next hv =>
      have := admissible_tail hm hy hv
      exact mix_prob (afterWait_meas hc hl _ _) (afterWait_prob hc _ _)

omit [NormedSpace ℝ X] in
theorem ageDistribution_pay (hc : Canonical A L) (hl : Measurable L)
    (hm : Marks (clockK K)) (t : ℝ) (hy : z ∈ admitsAge K)
    (hf : Measurable (Function.uncurry f)) (hb : ∀ z, |Function.uncurry f z| ≤ C) :
    ∫ y, Function.uncurry f y ∂ageDistribution L K t z = ageP L K t f z.1 z.2 := by
  rw [ageDistribution,ageP,lagging]
  split
  · exact born_integral hf _
  · next hv =>
      have := admissible_tail hm hy hv
      rw [mix_integral (afterWait_meas hc hl _ _) (afterWait_prob hc _ _) hf hb]
      simp_rw [afterWait_integral hf]
      rw [atAge,ite_eq_right hv,integral_smul_measure,ENNReal.toReal_inv,
        smul_eq_mul,measureReal_def,div_eq_mul_inv,mul_comm]

omit [NormedSpace ℝ X] in
theorem ageDistribution_supported (hc : Canonical A L)
    (h : JumpStarts L (filtration L) du (clockK K))
    (ht : 0 ≤ t) (hy : z ∈ admitsAge K) :
    ∀ᵐ y ∂ageDistribution L K t z, y ∈ admitsAge K := by
  let D := (admitsAge K)ᶜ
  let g := Function.curry (D.indicator (1 : X × ℝ → ℝ))
  have hd : MeasurableSet D := (admits_meas h.marks).compl
  have hg : Measurable (Function.uncurry g) := measurable_one.indicator hd
  have hb : ∀ y, |Function.uncurry g y| ≤ 1 := by
    intro y
    change |D.indicator (1 : X × ℝ → ℝ) y| ≤ 1
    by_cases hh : y ∈ D <;> simp [hh]
  have he : EqOn (Function.uncurry g) (Function.uncurry (fun _ _ => (0:ℝ))) (admitsAge K) :=
    fun y hmem => indicator_of_notMem (notMem_compl_iff.mpr hmem) _
  have hzero := ageP_congr hc h he ht z.1 z.2 hy.1
  have hm := ageDistribution_pay hc h.meas h.marks t hy hg hb
  rw [hzero,← ageDistribution_pay hc h.meas h.marks t hy
      (f:=fun _ _ => 0) (C:=0) measurable_const (fun _ => by simp [Function.uncurry])] at hm
  change (∫ y, D.indicator (1 : X × ℝ → ℝ) y ∂ageDistribution L K t z) = ∫ _y, (0:ℝ) ∂ageDistribution L K t z at hm
  rw [integral_indicator_one hd,integral_zero] at hm
  have := ageDistribution_prob hc h.meas h.marks t hy
  rw [ae_iff]
  change ageDistribution L K t z D = 0
  rw [← ofReal_measureReal,hm,ENNReal.ofReal_zero]

#print axioms admissible_tail
#print axioms ageDistribution_prob
#print axioms ageDistribution_pay
#print axioms ageDistribution_supported

end NonLocalLib.Application.H5Path
