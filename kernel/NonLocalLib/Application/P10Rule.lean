module

public import NonLocalLib.Application.P10
public import Mathlib.Analysis.Convex.Integral
public import Mathlib.Analysis.Convex.SpecificFunctions.Basic
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Group.Integral
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum

@[expose] public section

noncomputable section
open Set MeasureTheory Filter Topology
open scoped ENNReal RealInnerProductSpace

namespace NonLocalLib.Application.P10.Moments

/-!
# P10 · Integrable bonds on Lᵖ

We use a probability measure for the reference offset and include the
mass in the response. The displacement can be a spatial field or a
space-time field. Only the spatial coordinate is shifted in the latter
case. The truncation to the body is applied after the shift.
-/

variable {X E F Z : Type*}
    [NormedAddCommGroup X] [MeasurableSpace X] [BorelSpace X] [SecondCountableTopology X]
    [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    [NormedAddCommGroup F] [MeasurableSpace F] [BorelSpace F] [SecondCountableTopology F]
    [NormedSpace ℝ E] [NormedSpace ℝ F] [CompleteSpace F]
    [MeasurableSpace Z] {m : Measure X} [Measure.IsAddRightInvariant m] [SigmaFinite m]
    {Ω : Set X} {ν : Measure Z} [IsProbabilityMeasure ν] {p : ℝ≥0∞} [Fact (1 ≤ p)]

local notation "μ" => m.restrict Ω

structure Rule (Ω : Set X) (ν : Measure Z) (E F : Type*)
    [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [MeasurableSpace F] (C : ℝ) where
  domain : MeasurableSet Ω
  shift : Z → X
  ms : Measurable shift
  term : X → Z → E → E → F
  mt : ∀ {a b : X × Z → E}, Measurable a → Measurable b →
    Measurable (fun q : X × Z => term q.1 q.2 (a q) (b q))
  add : ∀ x z a b c d, term x z (a+c) (b+d) = term x z a b + term x z c d
  smul : ∀ x z (c : ℝ) a b, term x z (c • a) (c • b) = c • term x z a b
  pos : 0 ≤ C
  cap : ∀ᵐ z ∂ν, ∀ x a b, ‖term x z a b‖ ≤ C * max ‖a‖ ‖b‖

namespace Rule

variable {C : ℝ} (K : Rule Ω ν E F C)

def neighbor (x : X) (z : Z) := x + K.shift z

omit [BorelSpace E] [SecondCountableTopology E] [BorelSpace F]
    [SecondCountableTopology F] [CompleteSpace F] [IsProbabilityMeasure ν] in
theorem next_meas : Measurable (Function.uncurry K.neighbor) :=
  measurable_fst.add (K.ms.comp measurable_snd)

def bond (u : X → E) (x : X) (z : Z) :=
  {r | K.neighbor x r ∈ Ω}.indicator
    (fun r => K.term x r (u x) (u (K.neighbor x r))) z

def act (u : X → E) (x : X) := ∫ z, K.bond u x z ∂ν

omit [BorelSpace E] [SecondCountableTopology E] [BorelSpace F]
    [SecondCountableTopology F] [CompleteSpace F] [IsProbabilityMeasure ν] in
theorem bond_meas {u : X → E} (h : Measurable u) :
    Measurable (Function.uncurry (K.bond u)) :=
  (K.mt (h.comp measurable_fst) (h.comp K.next_meas)).indicator
    (K.next_meas K.domain)

omit [BorelSpace F] [SecondCountableTopology F] [CompleteSpace F] in
/-- Translation into the body preserves null sets in each offset. Fubini
then gives the statement with the observation point fixed first. -/
theorem transfer {u v : X → E} (hu : Measurable u) (hv : Measurable v)
    (h : u =ᵐ[μ] v) :
    ∀ᵐ x ∂μ, ∀ᵐ z ∂ν, K.neighbor x z ∈ Ω → u (K.neighbor x z) = v (K.neighbor x z) := by
  have d : MeasurableSet {q : X × Z | K.neighbor q.1 q.2 ∈ Ω →
      u (K.neighbor q.1 q.2) = v (K.neighbor q.1 q.2)} := by
    simp only [imp_iff_not_or]
    exact (K.next_meas K.domain).compl.union
      (measurableSet_eq_fun (hu.comp K.next_meas) (hv.comp K.next_meas))
  refine (Measure.ae_ae_comm d).mpr ?_
  have a : ∀ᵐ x ∂m, x ∈ Ω → u x = v x := (ae_restrict_iff' K.domain).mp h
  refine .of_forall fun z => ae_restrict_of_ae ?_
  exact (measurePreserving_add_right m (K.shift z)).quasiMeasurePreserving.ae a

omit [BorelSpace E] [SecondCountableTopology E] [BorelSpace F]
    [SecondCountableTopology F] [CompleteSpace F] in
private theorem endpoint {g : X → ℝ} (hg : Measurable g) (ig : Integrable g μ)
    (ng : ∀ x, 0 ≤ g x) :
    Integrable (fun q : X × Z => Ω.indicator g (K.neighbor q.1 q.2)) ((μ).prod ν) ∧
    (∫ q : X × Z, Ω.indicator g (K.neighbor q.1 q.2) ∂(μ).prod ν) ≤ ∫ x, g x ∂μ := by
  let f (q : Z × X) := Ω.indicator g (K.neighbor q.2 q.1)
  have h : Measurable f := (hg.indicator K.domain).comp (K.next_meas.comp measurable_swap)
  have nn (x : X) : 0 ≤ Ω.indicator g x := indicator_nonneg (fun x _ => ng x) _
  have i := (integrable_indicator_iff K.domain).mpr ig
  have j (z : Z) : Integrable (fun x => f (z,x)) μ :=
    (i.comp_add_right (K.shift z)).integrableOn
  have n (z : Z) (x : X) : 0 ≤ f (z,x) := nn _
  have b (z : Z) : (∫ x, f (z,x) ∂μ) ≤ ∫ x, g x ∂μ := by
    refine (setIntegral_le_integral (i.comp_add_right (K.shift z))
      (.of_forall fun x => nn _)).trans_eq ?_
    rw [integral_add_right_eq_self, integral_indicator K.domain]
  have a : Integrable (fun z => ∫ x, f (z,x) ∂μ) ν := by
    apply (integrable_const (∫ x, g x ∂μ)).mono'
      h.stronglyMeasurable.integral_prod_right'.aestronglyMeasurable
    refine .of_forall fun z => ?_
    rw [Real.norm_of_nonneg (integral_nonneg (n z))]
    exact b z
  have l : Integrable f (ν.prod μ) := by
    apply (integrable_prod_iff h.aestronglyMeasurable).mpr
    refine ⟨.of_forall j, ?_⟩
    simp_rw [Real.norm_of_nonneg (n _ _)]
    exact a
  refine ⟨l.swap, ?_⟩
  change (∫ q, f q.swap ∂(μ).prod ν) ≤ _
  rw [integral_prod_swap f, integral_prod _ l]
  exact (integral_mono a (integrable_const _) b).trans_eq (by simp)

omit [NormedAddCommGroup X] [BorelSpace X] [SecondCountableTopology X] [MeasurableSpace E]
    [BorelSpace E] [SecondCountableTopology E] [NormedSpace ℝ E] [m.IsAddRightInvariant]
    [SigmaFinite m] in
private theorem power (hp : p ≠ ∞) (u : Lp E p μ) :
    ‖u‖ ^ p.toReal = ∫ x, ‖u x‖ ^ p.toReal ∂μ := by
  have h₀ := zero_lt_one.trans_le (Fact.out : (1:ℝ≥0∞) ≤ p)
  have h := ENNReal.toReal_pos h₀.ne' hp
  rw [Lp.norm_def, (Lp.memLp u).eLpNorm_eq_integral_rpow_norm h₀.ne' hp,
    ENNReal.toReal_ofReal (by positivity), ← Real.rpow_mul (by positivity),
    inv_mul_cancel₀ h.ne', Real.rpow_one]

def extent (u : X → E) (q : X × Z) (r : ℝ) :=
  ‖u q.1‖ ^ r + Ω.indicator (fun x => ‖u x‖ ^ r) (K.neighbor q.1 q.2)

omit [SecondCountableTopology E] [BorelSpace F] [SecondCountableTopology F] [CompleteSpace F] in
private theorem major (hp : p ≠ ∞) (u : Lp E p μ) :
    Integrable (fun q => K.extent u q p.toReal) ((μ).prod ν) ∧
    (∫ q, K.extent u q p.toReal ∂(μ).prod ν) ≤ 2 * ‖u‖ ^ p.toReal := by
  have h₀ := zero_lt_one.trans_le (Fact.out : (1:ℝ≥0∞) ≤ p)
  have i := (Lp.memLp u).integrable_norm_rpow h₀.ne' hp
  have h := K.endpoint ((Lp.stronglyMeasurable u).measurable.norm.pow_const p.toReal)
    i (fun x => by positivity)
  have j : Integrable (fun q : X × Z => ‖u q.1‖ ^ p.toReal) ((μ).prod ν) := i.comp_fst ν
  refine ⟨j.add h.1, ?_⟩
  unfold extent
  rw [integral_add j h.1, integral_prod _ j, two_mul, power hp]
  exact add_le_add (by simp) h.2

omit [SecondCountableTopology E] [SecondCountableTopology F] [CompleteSpace F] in
private theorem product (hp : p ≠ ∞) (u : Lp E p μ) :
    Integrable (fun q : X × Z => ‖K.bond u q.1 q.2‖ ^ p.toReal) ((μ).prod ν) ∧
    (∫ q : X × Z, ‖K.bond u q.1 q.2‖ ^ p.toReal ∂(μ).prod ν) ≤
      C ^ p.toReal * (2 * ‖u‖ ^ p.toReal) := by
  have h := K.major hp u
  have j := h.1.const_mul (C ^ p.toReal)
  have m : AEStronglyMeasurable (fun q : X × Z => ‖K.bond u q.1 q.2‖ ^ p.toReal) ((μ).prod ν) :=
    ((K.bond_meas (Lp.stronglyMeasurable u).measurable).norm.pow_const
      p.toReal).aestronglyMeasurable
  have cp := K.pos
  have b : ∀ᵐ q : X × Z ∂(μ).prod ν, ‖K.bond u q.1 q.2‖ ^ p.toReal ≤
      C ^ p.toReal * K.extent u q p.toReal := by
    filter_upwards [Measure.quasiMeasurePreserving_snd.ae K.cap] with q hq
    by_cases ht : K.neighbor q.1 q.2 ∈ Ω
    · simp only [bond, indicator_of_mem (show q.2 ∈ {z | K.neighbor q.1 z ∈ Ω} from ht),
        extent, indicator_of_mem ht]
      refine (Real.rpow_le_rpow (norm_nonneg _) (hq q.1 _ _) ENNReal.toReal_nonneg).trans ?_
      rw [Real.mul_rpow cp (by positivity)]
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      rcases le_total ‖u q.1‖ ‖u (K.neighbor q.1 q.2)‖ with h|h
      · rw [max_eq_right h]
        exact le_add_of_nonneg_left (by positivity)
      rw [max_eq_left h]
      exact le_add_of_nonneg_right (by positivity)
    have r := ENNReal.toReal_pos (zero_lt_one.trans_le (Fact.out : (1:ℝ≥0∞) ≤ p)).ne' hp
    simp only [bond, indicator_of_notMem
      (show q.2 ∉ {z | K.neighbor q.1 z ∈ Ω} from ht),
      extent, indicator_of_notMem ht, norm_zero, Real.zero_rpow r.ne']
    positivity
  have i : Integrable (fun q : X × Z => ‖K.bond u q.1 q.2‖ ^ p.toReal) ((μ).prod ν) := by
    apply j.mono' m
    filter_upwards [b] with q hq
    rwa [Real.norm_of_nonneg (by positivity)]
  refine ⟨i, (integral_mono_ae i j b).trans ?_⟩
  rw [integral_const_mul]
  exact mul_le_mul_of_nonneg_left h.2 (by positivity)

omit [SecondCountableTopology E] [CompleteSpace F] in
private theorem jensen (hp : p ≠ ∞) (u : Lp E p μ) :
    (∀ᵐ x ∂μ, Integrable (K.bond u x) ν) ∧
    MemLp (K.act u) p μ ∧
    (∫ x, ‖K.act u x‖ ^ p.toReal ∂μ) ≤ C ^ p.toReal * (2 * ‖u‖ ^ p.toReal) := by
  have h₀ := zero_lt_one.trans_le (Fact.out : (1:ℝ≥0∞) ≤ p)
  have h₁ : 1 ≤ p.toReal := by
    simpa only [ENNReal.toReal_one] using ENNReal.toReal_mono hp (Fact.out : 1 ≤ p)
  have m := (K.bond_meas (Lp.stronglyMeasurable u).measurable).stronglyMeasurable
  have j := K.product hp u
  have b : ∀ᵐ x ∂μ, Integrable (K.bond u x) ν ∧
      ‖K.act u x‖ ^ p.toReal ≤ ∫ z, ‖K.bond u x z‖ ^ p.toReal ∂ν := by
    filter_upwards [j.1.prod_right_ae] with x ix
    have f : AEStronglyMeasurable (K.bond u x) ν :=
      (m.comp_measurable (measurable_const.prodMk measurable_id)).aestronglyMeasurable
    have i := ((integrable_norm_rpow_iff f h₀.ne' hp).mp ix).integrable (Fact.out : 1 ≤ p)
    refine ⟨i, (Real.rpow_le_rpow (norm_nonneg _)
      (norm_integral_le_integral_norm (K.bond u x)) ENNReal.toReal_nonneg).trans ?_⟩
    exact (convexOn_rpow h₁).map_integral_le
      (continuousOn_id.rpow_const (fun _ _ => Or.inr ENNReal.toReal_nonneg))
      isClosed_Ici (.of_forall fun z => norm_nonneg (K.bond u x z)) i.norm ix
  have ma : StronglyMeasurable (K.act u) := m.integral_prod_right'
  have i : Integrable (fun x => ‖K.act u x‖ ^ p.toReal) μ := by
    apply j.1.integral_prod_left.mono' (ma.measurable.norm.pow_const _).aestronglyMeasurable
    filter_upwards [b] with x hx
    rw [Real.norm_of_nonneg (by positivity)]
    exact hx.2
  refine ⟨b.mono fun _ hx => hx.1, (integrable_norm_rpow_iff ma.aestronglyMeasurable
    h₀.ne' hp).mp i, ?_⟩
  have bound := j.2
  rw [integral_prod _ j.1] at bound
  exact (integral_mono_ae i j.1.integral_prod_left (b.mono fun _ hx => hx.2)).trans bound

omit [CompleteSpace F] in
/-- The integral is well defined almost everywhere and gives a bounded
linear map on equivalence classes. The factor two is independent of p. -/
theorem bounded (hp : p ≠ ∞) :
    ∃ A : Lp E p μ →L[ℝ] Lp F p μ, ‖A‖ ≤ 2 * C ∧
    ∀ u : Lp E p μ, ⇑(A u) =ᵐ[μ] K.act u := by
  let B (u : Lp E p μ) : Lp F p μ := (K.jensen hp u).2.1.toLp _
  have coe (u : Lp E p μ) : ⇑(B u) =ᵐ[μ] K.act u := (K.jensen hp u).2.1.coeFn_toLp
  have meas (u : Lp E p μ) := (Lp.stronglyMeasurable u).measurable
  let L : Lp E p μ →ₗ[ℝ] Lp F p μ := {
    toFun := B
    map_add' := by
      intro u v
      have e := K.transfer (meas (u+v)) ((meas u).add (meas v)) (Lp.coeFn_add u v)
      apply Lp.ext
      filter_upwards [coe (u+v), Lp.coeFn_add (B u) (B v), coe u, coe v,
        Lp.coeFn_add u v, (K.jensen hp u).1, (K.jensen hp v).1, e]
        with x hx h' hu hv a iu iv ex
      rw [hx, h', Pi.add_apply, hu, hv]
      unfold act
      rw [← integral_add iu iv]
      apply integral_congr_ae
      filter_upwards [ex] with z ez
      by_cases hz : K.neighbor x z ∈ Ω
      · simp only [bond, indicator_of_mem (show z ∈ {r | K.neighbor x r ∈ Ω} from hz),
          a, ez hz, Pi.add_apply, K.add]
      simp only [bond, indicator_of_notMem (show z ∉ {r | K.neighbor x r ∈ Ω} from hz),
        add_zero]
    map_smul' := by
      intro c u
      have e := K.transfer (v := c • ⇑u) (meas (c • u)) (measurable_const.smul (meas u)) (Lp.coeFn_smul c u)
      apply Lp.ext
      filter_upwards [coe (c • u), Lp.coeFn_smul c (B u), coe u, Lp.coeFn_smul c u, e]
        with x hx h' hu a ex
      change B (c • u) x = (c • B u : Lp F p μ) x
      rw [hx, h', Pi.smul_apply, hu]
      unfold act
      rw [← integral_smul]
      apply integral_congr_ae
      filter_upwards [ex] with z ez
      by_cases hz : K.neighbor x z ∈ Ω
      · simp only [bond, indicator_of_mem (show z ∈ {r | K.neighbor x r ∈ Ω} from hz),
          a, ez hz, Pi.smul_apply, K.smul]
      simp only [bond, indicator_of_notMem (show z ∉ {r | K.neighbor x r ∈ Ω} from hz),
        smul_zero] }
  have cp := K.pos
  have estimate (u : Lp E p μ) : ‖L u‖ ≤ 2*C*‖u‖ := by
    have h₁ : 1 ≤ p.toReal := by
      simpa only [ENNReal.toReal_one] using ENNReal.toReal_mono hp (Fact.out : 1 ≤ p)
    apply (Real.rpow_le_rpow_iff (norm_nonneg _) (by positivity)
      (zero_lt_one.trans_le h₁)).mp
    change ‖B u‖ ^ p.toReal ≤ _
    rw [power hp, Real.mul_rpow (by positivity) (norm_nonneg _),
      Real.mul_rpow (by norm_num) cp]
    have eq : (∫ x, ‖B u x‖ ^ p.toReal ∂μ) = ∫ x, ‖K.act u x‖ ^ p.toReal ∂μ := by
      apply integral_congr_ae
      filter_upwards [coe u] with x hx
      rw [hx]
    rw [eq]
    refine (K.jensen hp u).2.2.trans ?_
    rw [← mul_assoc, mul_comm _ 2]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (Real.self_le_rpow_of_one_le (by norm_num) h₁) (by positivity)) (by positivity)
  exact ⟨L.mkContinuous _ estimate, L.mkContinuous_norm_le (by positivity) estimate, coe⟩

end Rule

end NonLocalLib.Application.P10.Moments

end
