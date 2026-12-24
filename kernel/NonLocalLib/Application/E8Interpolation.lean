module

public import NonLocalLib.Application.E8Spaces
public import Mathlib.Analysis.Normed.Group.Quotient
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import Mathlib.MeasureTheory.Function.Holder
public import Mathlib.MeasureTheory.Function.LpSpace.Complete
public import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
public import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# E8 · Complete J interpolation spaces

Bonforte, Sire and Vázquez, Appendix 2, Theorem 8.1, 2015 journal
PDF p. 38, (131)–(133). Use logarithmic coordinates r=log t for
dt/t. Let i,j embed the two spaces into their Banach sum W.
A representation is its pair of weighted coordinates
(exp(-θr) f(exp r), exp((1-θ)r) f(exp r)). Its product norm is the
maximum in (131), multiplied by exp(-θr). Work modulo a.e. equality.
The quotient identifies precisely those representations having the
same integral in W. The two estimates are in the directions needed
for the inclusions, not the reversed inequalities printed on p. 38.
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.E8J
open Real MeasureTheory Set Filter Topology E8Spaces
open scoped ENNReal
variable {X Y W : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedAddCommGroup W] [NormedSpace ℝ W]
variable {p q : ℝ≥0∞} [Fact (1 ≤ q)] {θ : ℝ}

/-- Equality in the ambient sum of the unweighted representatives. -/
def graph (i : X →L[ℝ] W) (j : Y →L[ℝ] W) (q : ℝ≥0∞) [Fact (1 ≤ q)] :
    Submodule ℝ (Lp (X × Y) q (volume : Measure ℝ)) where
  carrier := {z | ∀ᵐ t : ℝ, exp t • i (z t).1 = j (z t).2}
  zero_mem' := by
    filter_upwards [Lp.coeFn_zero (X × Y) q (volume : Measure ℝ)] with t _
    simp
  add_mem' := by
    intro a b ha hb
    change ∀ᵐ t : ℝ, exp t • i (a t).1 = j (a t).2 at ha
    change ∀ᵐ t : ℝ, exp t • i (b t).1 = j (b t).2 at hb
    filter_upwards [ha,hb,Lp.coeFn_add a b] with t h₁ h₂ h₃
    rw [h₃]
    simp [smul_add,h₁,h₂]
  smul_mem' := by
    intro a z hz
    change ∀ᵐ t : ℝ, exp t • i (z t).1 = j (z t).2 at hz
    filter_upwards [hz,Lp.coeFn_smul a z] with t h₁ h₂
    simp [h₂,smul_comm (exp t) a,h₁]

theorem together {i : X →L[ℝ] W} {j : Y →L[ℝ] W} (z : graph i j q) :
    ∀ᵐ t : ℝ, exp t • i (z.val t).1 = j (z.val t).2 := z.property

theorem graph_closed (i : X →L[ℝ] W) (j : Y →L[ℝ] W) :
    IsClosed (graph i j q : Set (Lp (X × Y) q (volume : Measure ℝ))) := by
  apply isSeqClosed_iff_isClosed.mp
  intro z x hz hx
  obtain ⟨u, _, h⟩ := (tendstoInMeasure_of_tendsto_Lp hx).exists_seq_tendsto_ae
  have ha : ∀ᵐ t : ℝ, ∀ n, exp t • i (z (u n) t).1 = j (z (u n) t).2 :=
    ae_all_iff.mpr (fun n => hz (u n))
  filter_upwards [ha,h] with t ht hn
  have h₁ := (i.continuous.continuousAt.tendsto.comp ((continuous_fst.tendsto _).comp hn)).const_smul (exp t)
  have h₂ := j.continuous.continuousAt.tendsto.comp ((continuous_snd.tendsto _).comp hn)
  exact tendsto_nhds_unique (h₁.congr' (Eventually.of_forall ht)) h₂

instance graphComplete [CompleteSpace X] [CompleteSpace Y] (i : X →L[ℝ] W) (j : Y →L[ℝ] W) :
    CompleteSpace (graph i j q) := (graph_closed i j).completeSpace_coe

/-- The dual weight on a half-line. -/
theorem half_mem {s : Set ℝ} (hs : MeasurableSet s) {a : ℝ} (hp : 1 ≤ p)
    (bounded : ∀ x ∈ s, a * x ≤ 0)
    (decay : ∀ d : ℝ, 0 < d → p ≠ ∞ → IntegrableOn (fun x => exp (d * a * x)) s) :
    MemLp (s.indicator (fun x => exp (a * x))) p volume := by
  rw [memLp_indicator_iff_restrict hs.nullMeasurableSet]
  have hc : Continuous (fun x : ℝ => exp (a * x)) := (continuous_const.mul continuous_id').rexp
  by_cases h : p = ∞
  · rw [h]
    apply memLp_top_of_bound hc.aestronglyMeasurable 1
    filter_upwards [ae_restrict_mem hs] with x hx
    rw [Real.norm_eq_abs,abs_of_pos (exp_pos _)]
    exact exp_le_one_iff.mpr (bounded x hx)
  · have h0 := (zero_lt_one.trans_le hp).ne'
    rw [← integrable_norm_rpow_iff hc.aestronglyMeasurable h0 h]
    apply (decay p.toReal (ENNReal.toReal_pos h0 h) h).congr
    filter_upwards with t
    rw [Real.norm_eq_abs,abs_of_pos (exp_pos _),← Real.exp_mul]
    congr 1
    ring

/-- Includes the endpoints θ=0 and θ=1 only when q=1. -/
def Admissible (q : ℝ≥0∞) (θ : ℝ) : Prop :=
  0 ≤ θ ∧ θ ≤ 1 ∧ (q ≠ 1 → 0 < θ ∧ θ < 1)

variable (i : X →L[ℝ] W) (j : Y →L[ℝ] W)

/-- Use the first coordinate below zero and the second above it. -/
def evaluator (θ t : ℝ) : (X × Y) →L[ℝ] W :=
  ((Iic (0 : ℝ)).indicator (fun s => exp (θ * s)) t) •
      (i.comp (ContinuousLinearMap.fst ℝ X Y)) +
    ((Ioi (0 : ℝ)).indicator (fun s => exp ((θ - 1) * s)) t) •
      (j.comp (ContinuousLinearMap.snd ℝ X Y))

variable [Fact (1 ≤ p)] [p.HolderConjugate q]

omit [Fact (1 ≤ q)] in
theorem evaluator_mem (h : Admissible q θ) : MemLp (evaluator i j θ) p volume := by
  have hq (hp : p ≠ ∞) : q ≠ 1 := by
    intro h1
    have : p.HolderConjugate 1 := h1 ▸ (inferInstance : p.HolderConjugate q)
    have : ENNReal.HolderConjugate 1 p := ENNReal.HolderConjugate.symm
    exact hp (ENNReal.HolderConjugate.unique 1 p ∞)
  have hl := half_mem (a := θ) (p := p) (measurableSet_Iic (a := (0 : ℝ))) Fact.out
    (fun _ hx => mul_nonpos_of_nonneg_of_nonpos h.1 hx)
    (fun _ hd hp => integrableOn_exp_mul_Iic (mul_pos hd (h.2.2 (hq hp)).1) 0)
  have hr := half_mem (a := θ - 1) (p := p) (measurableSet_Ioi (a := (0 : ℝ))) Fact.out
    (fun _ hx => mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr h.2.1) (le_of_lt hx))
    (fun _ hd hp => integrableOn_exp_mul_Ioi
      (mul_neg_of_pos_of_neg hd (sub_neg.mpr (h.2.2 (hq hp)).2)) 0)
  exact (hl.continuousLinearMap_comp (ContinuousLinearMap.toSpanSingleton ℝ
    (i.comp (ContinuousLinearMap.fst ℝ X Y)))).add
    (hr.continuousLinearMap_comp (ContinuousLinearMap.toSpanSingleton ℝ
      (j.comp (ContinuousLinearMap.snd ℝ X Y))))

/-- On the graph both choices give the same unweighted value. -/
theorem unweight (z : graph i j q) (θ : ℝ) :
    ∀ᵐ t : ℝ, evaluator i j θ t (z.val t) = exp (θ * t) • i (z.val t).1 := by
  filter_upwards [together z] with t ht
  by_cases h : t ≤ 0
  · simp [evaluator,h,not_lt.mpr h]
  · have he : exp ((θ-1)*t) * exp t = exp (θ*t) := by
      rw [← exp_add]
      congr 1
      ring
    simp [evaluator,h,lt_of_not_ge h,← ht,smul_smul,he]

/-- Unit interval lift in logarithmic time, supported on t in [1,e]. -/
def liftFn (θ : ℝ) (v : X × Y) : ℝ → X × Y :=
  (Icc (0 : ℝ) 1).indicator (fun t => (exp (-θ * t) • v.1, exp ((1 - θ) * t) • v.2))

def box : ℝ → ℝ := (Icc (0 : ℝ) 1).indicator (fun _ => (1 : ℝ))

omit [Fact (1 ≤ q)] in
theorem box_mem : MemLp box q volume := by
  unfold box
  rw [memLp_indicator_iff_restrict measurableSet_Icc.nullMeasurableSet]
  exact memLp_const _

omit [Fact (1 ≤ q)] in
theorem lift_bound (h : Admissible q θ) (v : X × Y) (t : ℝ) :
    ‖liftFn θ v t‖ ≤ (exp 1 * ‖v‖) * ‖box t‖ := by
  by_cases ht : t ∈ Icc (0 : ℝ) 1
  · simp only [liftFn,box,indicator_of_mem ht,norm_one,mul_one,Prod.norm_def,
      norm_smul,Real.norm_eq_abs,abs_of_pos (exp_pos _)]
    have h₁ : -θ * t ≤ 1 :=
      (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr h.1) ht.1).trans zero_le_one
    have h₂ : (1 - θ) * t ≤ 1 :=
      (mul_le_of_le_one_left ht.1 (sub_le_self _ h.1)).trans ht.2
    exact max_le (mul_le_mul (exp_le_exp.mpr h₁) (le_max_left _ _) (norm_nonneg _) (exp_pos _).le)
      (mul_le_mul (exp_le_exp.mpr h₂) (le_max_right _ _) (norm_nonneg _) (exp_pos _).le)
  · simp [liftFn,box,ht]

omit [Fact (1 ≤ q)] in
theorem lift_mem (h : Admissible q θ) (v : X × Y) : MemLp (liftFn θ v) q volume := by
  unfold liftFn
  rw [memLp_indicator_iff_restrict measurableSet_Icc.nullMeasurableSet]
  have hc : Continuous (fun t : ℝ => (exp (-θ * t) • v.1, exp ((1 - θ) * t) • v.2)) :=
    ((continuous_const.mul continuous_id').rexp.smul continuous_const).prodMk
      ((continuous_const.mul continuous_id').rexp.smul continuous_const)
  apply MemLp.of_bound hc.aestronglyMeasurable (exp 1 * ‖v‖)
  filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
  simpa [liftFn,box,ht] using lift_bound h v t

theorem lift_graph (h : Admissible q θ) (v : X × Y) (hv : i v.1 = j v.2) :
    (lift_mem h v).toLp _ ∈ graph i j q := by
  filter_upwards [(lift_mem h v).coeFn_toLp] with t ht
  rw [ht]
  by_cases hs : t ∈ Icc (0 : ℝ) 1
  · have he : exp t * exp (-θ * t) = exp ((1 - θ) * t) := by
      rw [← exp_add]
      congr 1
      ring
    rw [neg_mul] at he
    simp [liftFn,hs,smul_smul,he,hv]
  · simp [liftFn,hs]

def liftBound (q : ℝ≥0∞) [Fact (1 ≤ q)] :=
  exp 1 * ‖(box_mem (q := q)).toLp box‖

theorem lift_norm (h : Admissible q θ) (v : X × Y) :
    ‖(lift_mem h v).toLp _‖ ≤ liftBound q * ‖v‖ := by
  unfold liftBound
  rw [mul_right_comm]
  apply Lp.norm_le_mul_norm_of_ae_le_mul
  filter_upwards [(lift_mem h v).coeFn_toLp,(box_mem (q := q)).coeFn_toLp] with t h₁ h₂
  rw [h₁,h₂]
  exact lift_bound h v t

variable [CompleteSpace W]

/-- The integral in (133), bounded on the full closed graph by Hölder. -/
def reconstruct (p : ℝ≥0∞) [Fact (1 ≤ p)] [p.HolderConjugate q] (h : Admissible q θ) :
    graph i j q →L[ℝ] W :=
  (((ContinuousLinearMap.id ℝ ((X × Y) →L[ℝ] W)).lpPairing volume p q
    ((evaluator_mem i j (p := p) h).toLp _))).comp (graph i j q).subtypeL

theorem reconstruct_spec (h : Admissible q θ) (z : graph i j q) :
    Integrable (fun t => exp (θ * t) • i (z.val t).1) ∧
    reconstruct i j p h z = ∫ t, exp (θ * t) • i (z.val t).1 := by
  let op := ContinuousLinearMap.id ℝ ((X × Y) →L[ℝ] W)
  let e := (evaluator_mem i j (p := p) h).toLp _
  have he : ∀ᵐ t : ℝ, op (e t) (z.val t) = exp (θ * t) • i (z.val t).1 := by
    filter_upwards [(evaluator_mem i j (p := p) h).coeFn_toLp, unweight i j z θ] with t ht ht'
    change evaluator i j θ t (z.val t) = _ at ht'
    change e t = _ at ht
    rw [ht]
    exact ht'
  constructor
  · exact (L1.integrable_coeFn (op.holder 1 e z.val)).congr
      ((op.coeFn_holder (r := 1) e z.val).trans he)
  · exact (op.lpPairing_eq_integral e z.val).trans (integral_congr_ae he)

theorem lift_integral (h : Admissible q θ) (v : X × Y) (hv : i v.1 = j v.2) :
    ∃ z : graph i j q, reconstruct i j p h z = i v.1 ∧ ‖z‖ ≤ liftBound q * ‖v‖ := by
  let z : graph i j q := ⟨_, lift_graph i j h v hv⟩
  refine ⟨z, ?_, lift_norm h v⟩
  rw [(reconstruct_spec i j h z (p := p)).2]
  calc
    _ = ∫ t : ℝ, (Icc (0 : ℝ) 1).indicator (fun _ => i v.1) t := by
      apply integral_congr_ae
      filter_upwards [(lift_mem h v).coeFn_toLp] with t ht
      change z.val t = _ at ht
      rw [ht]
      by_cases hs : t ∈ Icc (0 : ℝ) 1
      · have he : exp (θ * t) * exp (-θ * t) = 1 := by
          rw [← exp_add,neg_mul,add_neg_cancel,exp_zero]
        rw [neg_mul] at he
        simp [liftFn,hs,smul_smul,he]
      · simp [liftFn,hs]
    _ = i v.1 := by
      rw [integral_indicator measurableSet_Icc,setIntegral_const,volume_real_Icc]
      simp

end NonLocalLib.Application.E8J

namespace NonLocalLib.Application.E8J
open Real MeasureTheory Set Filter Topology E8Spaces
open scoped ENNReal

/-- The norm of a representation class is exactly the infimum in (132). -/
theorem quotient_cost {V Z : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z] (R : V →L[ℝ] Z) (v : V) :
    ‖(Submodule.Quotient.mk v : V ⧸ R.toLinearMap.ker)‖ = cost R (R v) := by
  change ‖QuotientAddGroup.mk' R.toLinearMap.ker.toAddSubgroup v‖ = _
  rw [quotient_norm_mk_eq, cost]
  congr 1
  ext b
  constructor
  · rintro ⟨w, hw, rfl⟩
    change R w = 0 at hw
    exact ⟨v + w, by simp [hw], rfl⟩
  · rintro ⟨w, hw, rfl⟩
    refine ⟨w - v, ?_, by simp⟩
    change R (w - v) = 0
    rw [map_sub, hw, sub_self]

/-- Begin with any bounded reconstruction R. A bounded lift of each
input suffices. There is no requirement of a linear choice of lifts. -/
theorem sandwich {V I Z : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
    [NormedAddCommGroup I] [NormedSpace ℝ I] [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    (R : V →L[ℝ] Z) (A : I →L[ℝ] Z) (inj : Function.Injective A)
    {B : ℝ} (lift : ∀ x : I, ∃ v, R v = A x ∧ ‖v‖ ≤ B * ‖x‖) :
    CompleteSpace (V ⧸ R.toLinearMap.ker) ∧
    ∃ P : I →L[ℝ] V ⧸ R.toLinearMap.ker, ∃ U : V ⧸ R.toLinearMap.ker →L[ℝ] Z,
      Function.Injective P ∧ Function.Injective U ∧
      (∀ x, U (P x) = A x) ∧ (∀ v, U (Submodule.Quotient.mk v) = R v) ∧
      ∀ z, ‖z‖ = cost R (U z) := by
  let Q := R.toLinearMap.ker
  have hc : IsClosed (Q : Set V) := R.isClosed_ker
  let e := R.toLinearMap.quotKerEquivRange
  let U := R.toLinearMap.range.subtype.comp e.toLinearMap
  have hu : Function.Injective U := Subtype.val_injective.comp e.injective
  have hR (v : V) : U (Submodule.Quotient.mk v) = R v := rfl
  have he (z : V ⧸ Q) : ‖z‖ = cost R (U z) := by
    obtain ⟨v,rfl⟩ := Submodule.Quotient.mk_surjective Q z
    rw [hR,quotient_cost]
  have ub (z : V ⧸ Q) : ‖U z‖ ≤ (‖R‖ + 1) * ‖z‖ := by
    rw [he]
    exact (interpolation_cost R A lift).2 (U z) (e z).property
  have incl (x : I) : A x ∈ R.toLinearMap.range := by
    obtain ⟨v,hv,_⟩ := lift x
    exact ⟨v,hv⟩
  let P := e.symm.toLinearMap.comp (A.toLinearMap.codRestrict R.toLinearMap.range incl)
  have hp (x : I) : U (P x) = A x := by
    change (e (e.symm ⟨A x, incl x⟩)).val = _
    rw [e.apply_symm_apply]
  have pb (x : I) : ‖P x‖ ≤ B * ‖x‖ := by
    rw [he,hp]
    exact (interpolation_cost R A lift).1 x
  refine ⟨inferInstance, P.mkContinuous B pb, U.mkContinuous _ ub, ?_, hu, hp, hR, he⟩
  intro x y h
  change P x = P y at h
  exact inj ((hp x).symm.trans ((congrArg U h).trans (hp y)))

variable {X Y W : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedAddCommGroup W] [NormedSpace ℝ W]
variable (i : X →L[ℝ] W) (j : Y →L[ℝ] W) {q : ℝ≥0∞} [Fact (1 ≤ q)] {θ : ℝ}

/-- The intersection with its maximum norm, realized inside the product. -/
def common : Submodule ℝ (X × Y) :=
  ((i.comp (ContinuousLinearMap.fst ℝ X Y)) - (j.comp (ContinuousLinearMap.snd ℝ X Y))).toLinearMap.ker

theorem same (v : common i j) : i v.val.1 = j v.val.2 :=
  sub_eq_zero.mp v.property

def embed : common i j →L[ℝ] W :=
  (i.comp (ContinuousLinearMap.fst ℝ X Y)).comp (common i j).subtypeL

theorem embed_injective (hi : Function.Injective i) (hj : Function.Injective j) :
    Function.Injective (embed i j) := by
  intro a b h
  change i a.val.1 = i b.val.1 at h
  exact Subtype.ext (Prod.ext (hi h) (hj ((same i j a).symm.trans (h.trans (same i j b)))))

/-- Undo the two logarithmic weights at one point. -/
def coordinates (θ t : ℝ) (v : X × Y) :=
  (exp (θ * t) • v.1, exp ((θ - 1) * t) • v.2)

theorem coordinates_agree (z : graph i j q) (θ : ℝ) :
    ∀ᵐ t : ℝ, coordinates θ t (z.val t) ∈ common i j := by
  filter_upwards [together z] with t ht
  change i (exp (θ * t) • (z.val t).1) - j (exp ((θ-1)*t) • (z.val t).2) = 0
  rw [map_smul,map_smul,← ht,smul_smul,← exp_add,show (θ - 1)*t + t = θ*t by ring,sub_self]

theorem coordinate_norm (θ t : ℝ) (v : X × Y) :
    ‖v‖ = exp (-(θ * t)) * max ‖(coordinates θ t v).1‖
      (exp t * ‖(coordinates θ t v).2‖) := by
  have h : exp t * exp ((θ - 1)*t) = exp (θ * t) := by
    rw [← exp_add]
    congr 1
    ring
  simp only [coordinates, Prod.norm_def, norm_smul, Real.norm_eq_abs, abs_of_pos (exp_pos _)]
  rw [← mul_assoc,h,← mul_max_of_nonneg _ _ (exp_pos _).le,← mul_assoc,exp_neg,
    inv_mul_cancel₀ (exp_pos _).ne',one_mul]

-- claim: E8-t8-1@1
/-- For a compatible real Banach couple in its sum W, the J space
in logarithmic time is the complete separated quotient by equality
of Bochner integrals. Its norm is the infimum of the representation
norms. The two bounded linear injections compose to the given
inclusion of the intersection into the sum. -/
theorem interpolation [CompleteSpace X] [CompleteSpace Y] [CompleteSpace W]
    (hi : Function.Injective i) (hj : Function.Injective j) (h : Admissible q θ) :
    ∃ R : graph i j q →L[ℝ] W,
      (∀ z : graph i j q, (∀ᵐ t : ℝ, coordinates θ t (z.val t) ∈ common i j) ∧
        (∀ t : ℝ, ‖z.val t‖ = exp (-(θ * t)) * max ‖(coordinates θ t (z.val t)).1‖
          (exp t * ‖(coordinates θ t (z.val t)).2‖)) ∧
        Integrable (fun t => exp (θ * t) • i (z.val t).1) ∧
        R z = ∫ t, exp (θ * t) • i (z.val t).1) ∧
      IsClosed (R.toLinearMap.ker : Set (graph i j q)) ∧
      CompleteSpace (graph i j q ⧸ R.toLinearMap.ker) ∧
      ∃ P : common i j →L[ℝ] graph i j q ⧸ R.toLinearMap.ker,
      ∃ U : graph i j q ⧸ R.toLinearMap.ker →L[ℝ] W,
        Function.Injective P ∧ Function.Injective U ∧
        (∀ v, U (P v) = i v.val.1) ∧ (∀ z, U (Submodule.Quotient.mk z) = R z) ∧
        ∀ w, ‖w‖ = cost R (U w) := by
  have : q.HolderConjugate q.conjExponent := ENNReal.HolderConjugate.conjExponent Fact.out
  have : q.conjExponent.HolderConjugate q := ENNReal.HolderConjugate.symm
  have : Fact (1 ≤ q.conjExponent) := ⟨ENNReal.HolderConjugate.one_le _ q⟩
  let R := reconstruct i j q.conjExponent h
  refine ⟨R, ?_, R.isClosed_ker, ?_⟩
  · intro z
    exact ⟨coordinates_agree i j z θ, fun t => coordinate_norm θ t _,
      reconstruct_spec i j h z (p := q.conjExponent)⟩
  · exact sandwich R (embed i j) (embed_injective i j hi hj)
      (B := liftBound q) (fun v => lift_integral i j h v.val (same i j v))

#print axioms interpolation

end NonLocalLib.Application.E8J
