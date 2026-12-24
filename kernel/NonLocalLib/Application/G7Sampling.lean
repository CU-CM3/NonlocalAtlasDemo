module

public import Mathlib.MeasureTheory.Integral.Pi
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.MeasureTheory.Measure.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.G7Sampling

open Set MeasureTheory Real


variable {E : Type} [MeasurableSpace E] {μ : Measure E} [IsProbabilityMeasure μ]
    {a b B Q : ℝ}

theorem bounded {f : E → ℝ} (hm : Measurable f) (hf : ∀ x, |f x| ≤ B) :
    Integrable f μ := by
  exact (integrable_const B).mono' hm.aestronglyMeasurable
    (ae_of_all _ fun x => by rw [Real.norm_eq_abs]; exact hf x)

theorem mgf {f : E → ℝ} (hm : Measurable f) (hf : ∀ x, |f x| ≤ B)
    (hb : 0 < b) (hle : b ≤ 1) (hB : 0 < B) (hq : (∫ x, f x^2 ∂μ) ≤ B^2*Q*a) :
    (∫ x, exp ((b/B)*f x) ∂μ) ≤ exp ((b/B)*(∫ x, f x ∂μ)+b^2*Q*a) := by
  let t := b/B
  have ht : 0 < t := div_pos hb hB
  have htf (x : E) : |t*f x| ≤ 1 := by
    rw [abs_mul,abs_of_pos ht]
    exact (mul_le_mul_of_nonneg_left (hf x) ht.le).trans
      ((div_mul_cancel₀ _ hB.ne').le.trans hle)
  have hi : Integrable f μ := bounded hm hf
  have hi' : Integrable (fun x => f x ^ 2) μ :=
    bounded (hm.pow_const _) (B := B^2) (fun x => by
      rw [abs_of_nonneg (sq_nonneg _)]
      exact sq_le_sq.mpr ((hf x).trans (le_abs_self _)))
  have hex : Integrable (fun x => exp (t*f x)) μ :=
    bounded (by fun_prop) (B := exp 1) (fun x => by
      rw [abs_of_pos (exp_pos _)]
      exact exp_le_exp.mpr ((le_abs_self _).trans (htf _)))
  have h : (∫ x, exp (t*f x) ∂μ) ≤ ∫ x, 1 + t*f x + t^2*f x^2 ∂μ := by
    refine integral_mono hex (((integrable_const _).add (hi.const_mul _)).add
      (hi'.const_mul _)) (fun x => ?_)
    nlinarith [(abs_le.mp (abs_exp_sub_one_sub_id_le (htf x))).2]
  have his : Integrable (fun x => 1 + t*f x) μ := (integrable_const _).add (hi.const_mul _)
  rw [integral_add his (hi'.const_mul _),
    integral_add (integrable_const _) (hi.const_mul _),integral_const_mul,integral_const_mul,
    integral_const,probReal_univ,one_smul] at h
  have e : t^2 * (B^2*Q*a) = b^2*Q*a := by
    unfold t
    field_simp
  refine h.trans (le_trans ?_ (add_one_le_exp _))
  change _ ≤ t * _ + _ + 1
  linarith only [mul_le_mul_of_nonneg_left hq (sq_nonneg t),e]

def sample (μ : Measure E) (n : ℕ) := Measure.pi (fun _ : Fin n => μ)

instance (n : ℕ) : IsProbabilityMeasure (sample μ n) := by unfold sample; infer_instance

theorem upper {f : E → ℝ} (hm : Measurable f) (hf : ∀ x, |f x| ≤ B)
    (hb : 0 < b) (hle : b ≤ 1) (hB : 0 < B) (ha : 0 < a) (hQ : 0 ≤ Q)
    (hq : (∫ x, f x^2 ∂μ) ≤ B^2*Q*a) (n : ℕ) (x : E) :
    let N := (n:ℝ)+1
    (sample μ n).real {z | N*(Q+1)*B*a*b < f x + (∑ i, f (z i)) - N*(∫ y, f y ∂μ)} ≤
      exp (2-N*a*b^2) := by
  intro N
  let m := ∫ y, f y ∂μ
  let t := b/B
  let T := N*(Q+1)*B*a*b + N*m - f x
  let F (z : Fin n → E) := ∏ i, exp (t*f (z i))
  have ht : 0 < t := div_pos hb hB
  have hi : Integrable f μ := bounded hm hf
  have hm' : |m| ≤ B := by
    refine abs_integral_le_integral_abs.trans ?_
    simpa using integral_mono hi.abs (integrable_const B) hf
  have htf (y : E) : |t*f y| ≤ 1 := by
    rw [abs_mul,abs_of_pos ht]
    exact (mul_le_mul_of_nonneg_left (hf y) ht.le).trans
      ((div_mul_cancel₀ _ hB.ne').le.trans hle)
  have hex : Integrable (fun y => exp (t*f y)) μ :=
    bounded (by fun_prop) (B := exp 1) (fun y => by
      rw [abs_of_pos (exp_pos _)]
      exact exp_le_exp.mpr ((le_abs_self _).trans (htf _)))
  have he : Integrable F (sample μ n) :=
    Integrable.fintype_prod (f := fun _ : Fin n => fun y => exp (t*f y)) (fun _ => hex)
  let S := {z | exp (t*T) ≤ F z}
  refine le_trans (measureReal_mono (μ := sample μ n) (s₂ := S) ?_ (measure_ne_top _ _)) ?_
  · intro z hz
    change N*(Q+1)*B*a*b < f x + (∑ i, f (z i)) - N*m at hz
    change exp (t*T) ≤ ∏ i, exp (t*f (z i))
    rw [← exp_sum,← Finset.mul_sum,exp_le_exp]
    apply mul_le_mul_of_nonneg_left _ ht.le
    unfold T
    linarith
  have h : exp (t*T) * (sample μ n).real S ≤ ∫ z, F z ∂sample μ n :=
    mul_meas_ge_le_integral_of_nonneg
      (ae_of_all _ fun z => Finset.prod_nonneg (fun i _ => (exp_pos _).le)) he _
  apply le_of_mul_le_mul_left _ (exp_pos (t*T))
  refine h.trans ?_
  unfold F sample
  rw [integral_fintype_prod_eq_prod (fun _ : Fin n => fun y => exp (t*f y)),
    Finset.prod_const,Finset.card_univ,Fintype.card_fin]
  refine (pow_le_pow_left₀ (integral_nonneg (fun _ => (exp_pos _).le))
    (mgf hm hf hb hle hB hq) _).trans ?_
  rw [← exp_natCast_mul,← exp_add,exp_le_exp]
  have e : t*B = b := div_mul_cancel₀ _ hB.ne'
  have em : -(1:ℝ) ≤ t*m := by
    have h' := mul_le_mul_of_nonneg_left (abs_le.mp hm').1 ht.le
    rw [mul_neg,e] at h'; linarith
  have ex := (abs_le.mp (htf x)).2
  have e' : t*T = N*(Q+1)*a*b^2 + N*t*m - t*f x := by
    unfold T
    rw [mul_sub,mul_add]
    have ee : t*(N*(Q+1)*B*a*b) = N*(Q+1)*a*b^2 := by
      calc
        _ = N*(Q+1)*a*b*(t*B) := by ring
        _ = _ := by rw [e]; ring
    rw [ee]; ring
  rw [e']
  change (n:ℝ)*(t*m+b^2*Q*a) ≤ _
  unfold N
  nlinarith only [em,ex,mul_nonneg (sq_nonneg b) (mul_nonneg hQ ha.le)]

def deviation {m : ℕ} (μ : Measure E) (f : E → E → ℝ) (i : Fin m) (z : Fin m → E) :=
  (∑ j, f (z i) (z j)) - (m:ℝ) * (∫ y, f (z i) y ∂μ)

theorem deviation_meas {m : ℕ} (μ : Measure E) [IsProbabilityMeasure μ] {f : E → E → ℝ}
    (h : Measurable (Function.uncurry f)) (i : Fin m) :
    Measurable (deviation μ f i) := by
  refine Measurable.sub (Finset.measurable_fun_sum _ (fun j _ => ?_)) ?_
  · have hp : Measurable (fun z : Fin m → E => (z i,z j)) :=
      (measurable_pi_apply i).prodMk (measurable_pi_apply j)
    exact h.comp hp
  have hm : Measurable (fun x => ∫ y, f x y ∂μ) :=
    h.stronglyMeasurable.integral_prod_right'.measurable
  exact measurable_const.mul (hm.comp (measurable_pi_apply i))

theorem center {f : E → E → ℝ} (hm : Measurable (Function.uncurry f))
    (hf : ∀ x y, |f x y| ≤ B) (hb : 0 < b) (hle : b ≤ 1) (hB : 0 < B)
    (ha : 0 < a) (hQ : 0 ≤ Q) (hq : ∀ x, (∫ y, f x y^2 ∂μ) ≤ B^2*Q*a)
    {n : ℕ} (i : Fin (n+1)) :
    let N := (n:ℝ)+1
    (sample μ (n+1)).real {z | N*(Q+1)*B*a*b < deviation μ f i z} ≤ exp (2-N*a*b^2) := by
  intro N
  let S := {z | N*(Q+1)*B*a*b < deviation μ f i z}
  let e := MeasurableEquiv.piFinSuccAbove (fun _ => E) i
  let T := e.symm ⁻¹' S
  have hm' : MeasurableSet T :=
    (measurableSet_lt measurable_const (deviation_meas μ hm i)).preimage e.symm.measurable
  have he : MeasurePreserving e.symm (μ.prod (sample μ n)) (sample μ (n+1)) :=
    (measurePreserving_piFinSuccAbove (fun _ => μ) i).symm
  have hupper (x : E) : (sample μ n).real (Prod.mk x ⁻¹' T) ≤ exp (2-N*a*b^2) := by
    refine (measureReal_mono (μ := sample μ n) ?_ (measure_ne_top _ _)).trans
      (upper (show Measurable (f x) from hm.comp (measurable_const.prodMk measurable_id))
        (hf x) hb hle hB ha hQ (hq x) n x)
    intro z hz
    change N*(Q+1)*B*a*b < deviation μ f i (i.insertNth x z) at hz
    rw [deviation,Fin.sum_univ_succAbove _ i] at hz
    simpa [N] using hz
  change (sample μ (n+1)).real S ≤ _
  rw [measureReal_def,← he.measure_preimage
    (measurableSet_lt measurable_const (deviation_meas μ hm i)).nullMeasurableSet,
    Measure.prod_apply hm']
  apply ENNReal.toReal_le_of_le_ofReal (exp_pos _).le
  refine (lintegral_mono (g := fun _ => ENNReal.ofReal (exp (2-N*a*b^2))) ?_).trans (by simp)
  intro x
  exact (ENNReal.le_ofReal_iff_toReal_le (measure_ne_top _ _) (exp_pos _).le).mpr (hupper x)


theorem concentration {ι : Type} [Fintype ι] (f : ι → E → E → ℝ)
    (hm : ∀ j, Measurable (Function.uncurry (f j))) (hf : ∀ j x y, |f j x y| ≤ B)
    (hb : 0 < b) (hle : b ≤ 1) (hB : 0 < B) (ha : 0 < a) (hQ : 0 ≤ Q)
    (hq : ∀ j x, (∫ y, f j x y^2 ∂μ) ≤ B^2*Q*a) (n : ℕ) :
    let N := (n:ℝ)+1
    ∃ S : Set (Fin (n+1) → E), MeasurableSet S ∧
      1 - Fintype.card ι * (N * (2*exp (2-N*a*b^2))) ≤ (sample μ (n+1)).real S ∧
      ∀ z ∈ S, ∀ i j, |deviation μ (f j) i z| ≤ N*(Q+1)*B*a*b := by
  intro N
  let D := N*(Q+1)*B*a*b
  let bad (j : ι) (i : Fin (n+1)) := {z | D < |deviation μ (f j) i z|}
  let S := ⋃ j, ⋃ i, bad j i
  have hs : MeasurableSet S := MeasurableSet.iUnion (fun j => MeasurableSet.iUnion (fun i =>
    measurableSet_lt measurable_const (continuous_abs.measurable.comp (deviation_meas μ (hm j) i))))
  refine ⟨Sᶜ,hs.compl,?_,?_⟩
  · let P := sample μ (n+1)
    let R := exp (2-N*a*b^2)
    have upper' (j : ι) (i : Fin (n+1)) : P.real (bad j i) ≤ 2*R := by
      let g (x y : E) := -f j x y
      have hg (x : E) : (∫ y, g x y^2 ∂μ) ≤ B^2*Q*a := by simpa [g] using hq j x
      have he := center (hm j) (hf j) hb hle hB ha hQ (hq j) i
      have he' := center (f := g) (hm j).neg (fun x y => by
        unfold g; rw [abs_neg]; exact hf j x y) hb hle hB ha hQ hg i
      let U := {z | D < deviation μ (f j) i z}
      let V := {z | D < deviation μ g i z}
      have inc : bad j i ⊆ U ∪ V := by
        intro z hz
        have e : deviation μ g i z = -deviation μ (f j) i z := by
          simp [deviation,g,Finset.sum_neg_distrib,integral_neg]
          ring
        change D < |deviation μ (f j) i z| at hz
        rcases lt_abs.mp hz with h|h
        · exact Or.inl h
        right
        change D < deviation μ g i z
        rw [e]
        linarith
      rw [two_mul]
      exact (measureReal_mono inc).trans ((measureReal_union_le _ _).trans (add_le_add he he'))
    rw [probReal_compl_eq_one_sub hs]
    apply sub_le_sub le_rfl
    refine (measureReal_iUnion_fintype_le _).trans ?_
    have h (j : ι) : P.real (⋃ i, bad j i) ≤ N * (2*R) := by
      refine (measureReal_iUnion_fintype_le _).trans ?_
      simpa [N] using Finset.sum_le_sum (s := Finset.univ) (fun i _ => upper' j i)
    simpa [R] using Finset.sum_le_sum (s := Finset.univ) (fun j _ => h j)
  intro z hz i j
  exact le_of_not_gt (fun h => hz (mem_iUnion.mpr ⟨j,mem_iUnion.mpr ⟨i,h⟩⟩))

#print axioms concentration

end NonLocalLib.Application.G7Sampling
