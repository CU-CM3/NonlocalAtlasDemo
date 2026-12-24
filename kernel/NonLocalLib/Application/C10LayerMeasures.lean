module

public import NonLocalLib.Application.C10
public import NonLocalLib.Application.C10Layers
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

open MeasureTheory Filter Topology Set NonLocalLib.Application.C10.Derivative NonLocalLib.Kernel.Translation NonLocalLib.Kernel.Fractional
open scoped RealInnerProductSpace ContDiff NNReal

noncomputable section

namespace NonLocalLib.Application.C10

namespace Layers

variable {n : ℕ} {s : ℝ} {f : Space n → ℝ}
  {φ : Space n → Space n} {D : VectorMeasure (Space n) (Space n)}

variable {u : ℕ → Space n → ℝ} {U : Set (Space n)}
  {V : ℝ → VectorMeasure (Space n) (Space n)}

theorem smoothValueBound (hD : Polar s f D) {g : Space n → ℝ}
    (hd : ContDiff ℝ ∞ g) (hc : HasCompactSupport g) (hb : ∀ x, g x ∈ Icc 0 1) :
    ‖smoothValue s f g‖ ≤ D.variation.real univ := by
  obtain ⟨_,v,hv,hn,_⟩ := hD
  rw [(scalarValue hd hc hb hv).2]
  have h : ∀ᵐ x ∂D.variation, ‖g x • v x‖ ≤ 1 := by
    filter_upwards [hn] with x hx
    rw [norm_smul,Real.norm_of_nonneg (hb x).1,hx,mul_one]
    exact (hb x).2
  simpa only [one_mul] using norm_integral_le_of_norm_le_const h

theorem smoothValueLimit (hD : Polar s f D) (hU : IsOpen U)
    (hd : ∀ k, ContDiff ℝ ∞ (u k)) (hc : ∀ k, HasCompactSupport (u k))
    (hb : ∀ k x, u k x ∈ Icc 0 1)
    (he : ∀ x, Tendsto (fun k => u k x) atTop (𝓝 (charField U x))) :
    Tendsto (fun k => smoothValue s f (u k)) atTop (𝓝 (D U)) := by
  obtain ⟨_,v,hv,_,hv'⟩ := hD
  have hit (k : ℕ) := scalarValue (hd k) (hc k) (hb k) hv
  have hb' (k : ℕ) : ∀ᵐ x ∂D.variation, ‖u k x • v x‖ ≤ ‖v x‖ := by
    filter_upwards with x
    rw [norm_smul,Real.norm_of_nonneg (hb k x).1]
    exact mul_le_of_le_one_left (norm_nonneg _) (hb k x).2
  have he' : ∀ᵐ x ∂D.variation, Tendsto (fun k => u k x • v x) atTop
      (𝓝 (U.indicator v x)) := by
    filter_upwards with x
    have h : U.indicator v x = charField U x • v x := by
      by_cases hx : x ∈ U <;> simp [charField,hx]
    rw [h]
    exact (he x).smul tendsto_const_nhds
  have hlim := tendsto_integral_of_dominated_convergence (μ:=D.variation)
    (F:=fun k x => u k x • v x) (f:=U.indicator v) (fun x => ‖v x‖)
    (fun k => (hit k).1.1) hv.1.norm hb' he'
  have hV : D U = ∫ x in U, v x ∂D.variation :=
    (congrArg (fun V : VectorMeasure (Space n) (Space n) => V U) hv').trans
      (withDensityᵥ_apply hv.1 hU.measurableSet)
  simp only [fun k => (hit k).2,hV]
  rw [integral_indicator hU.measurableSet] at hlim
  exact hlim

/-- Integration over t is stable under bounded approximation of Borel sets. -/
theorem boundLimit {F : ℕ → ℝ → Space n} {g : ℝ → Space n} {M : ℝ → ℝ}
    (hM : Integrable M) (hi : ∀ k, Integrable (F k))
    (hb : ∀ k, ∀ᵐ t, ‖F k t‖ ≤ M t)
    (hl : ∀ᵐ t, Tendsto (fun k => F k t) atTop (𝓝 (g t))) :
    Integrable g ∧ Tendsto (fun k => ∫ t, F k t) atTop (𝓝 (∫ t, g t)) := by
  refine ⟨hM.mono' (aestronglyMeasurable_of_tendsto_ae atTop (fun k => (hi k).1) hl) ?_,
    tendsto_integral_of_dominated_convergence M (fun k => (hi k).1) hM hb hl⟩
  filter_upwards [hl,ae_all_iff.mpr hb] with t ht ht'
  exact le_of_tendsto ht.norm (Eventually.of_forall ht')

def averaged (D : VectorMeasure (Space n) (Space n))
    (V : ℝ → VectorMeasure (Space n) (Space n)) (U : Set (Space n)) :=
  Integrable (fun t => V t U) ∧ D U = ∫ t, V t U

theorem openAveraged [NeZero n] (hs : 0 < s) (hs' : s < 1) (hf : Integrable f)
    (hD : Polar s f D) (hV : ∀ᵐ t, Polar s (above f t) (V t))
    (hi : Integrable (fun t => (V t).variation.real univ)) (hU : IsOpen U) :
    averaged D V U := by
  obtain ⟨u,hd,hc,hb,he⟩ := openCutoff hU
  have hl := smoothValueLimit hD hU hd hc hb he
  have h (k) := smoothValueLayers hs hs' hf (hd k) (hc k)
  have h1 (k) : ∀ᵐ t, ‖smoothValue s (above f t) (u k)‖ ≤ (V t).variation.real univ :=
    hV.mono fun _ h' => smoothValueBound h' (hd k) (hc k) (hb k)
  obtain ⟨hi',hl'⟩ := boundLimit (g:=fun t => V t U) hi (fun k => (h k).1) h1
    (hV.mono fun _ h' => smoothValueLimit h' hU hd hc hb he)
  refine ⟨hi',tendsto_nhds_unique ?_ hl'⟩
  exact hl.congr' (Eventually.of_forall fun k => (h k).2)

#print axioms openAveraged

theorem measureBound (D : VectorMeasure (Space n) (Space n))
    [IsFiniteMeasure D.variation] (U : Set (Space n)) :
    ‖D U‖ ≤ D.variation.real univ := by
  have h := ENNReal.toReal_mono (measure_ne_top D.variation univ)
    ((D.eNorm_measure_le_variation U).trans (measure_mono (subset_univ U)))
  simpa only [toReal_eNorm,Measure.real_def] using h

theorem allAveraged [NeZero n] (hs : 0 < s) (hs' : s < 1) (hf : Integrable f)
    (hD : Polar s f D) (hV : ∀ᵐ t, Polar s (above f t) (V t))
    (hi : Integrable (fun t => (V t).variation.real univ)) (hU : MeasurableSet U) :
    averaged D V U := by
  have hopen {W : Set (Space n)} (hW : IsOpen W) :=
    openAveraged hs hs' hf hD hV hi hW
  refine MeasurableSpace.induction_on_inter (C:=fun A _ => averaged D V A)
    BorelSpace.measurable_eq isPiSystem_isOpen
    (hopen isOpen_empty) (fun _ h => hopen h) ?_ ?_ U hU
  · intro A hA h
    have hu := hopen isOpen_univ
    simp only [averaged,VectorMeasure.of_compl hA]
    refine ⟨hu.1.sub h.1,?_⟩
    rw [integral_sub hu.1 h.1,← hu.2,← h.2]
  · intro W hd hm h
    let F := fun k t => ∑ i ∈ Finset.range k, V t (W i)
    have hi' (k : ℕ) : Integrable (F k) :=
      integrable_finsetSum _ fun i _ => (h i).1
    have hab (k : ℕ) : ∀ᵐ t, ‖F k t‖ ≤ (V t).variation.real univ := by
      filter_upwards [hV] with t ht
      have hv : IsFiniteMeasure (V t).variation := ht.1
      have hpair : (↑(Finset.range k) : Set ℕ).PairwiseDisjoint W :=
        fun i _ j _ hij => hd hij
      unfold F
      rw [← VectorMeasure.of_biUnion_finset hpair (fun i _ => hm i)]
      exact measureBound _ _
    have hl : ∀ᵐ t, Tendsto (fun k => F k t) atTop (𝓝 (V t (⋃ i, W i))) :=
      ae_of_all _ fun t => ((V t).m_iUnion hm hd).tendsto_sum_nat
    obtain ⟨hi'',ht⟩ := boundLimit hi hi' hab hl
    refine ⟨hi'',tendsto_nhds_unique ?_ ht⟩
    apply (D.m_iUnion hm hd).tendsto_sum_nat.congr'
    filter_upwards with k
    unfold F
    rw [integral_finsetSum _ (fun i _ => (h i).1)]
    exact Finset.sum_congr rfl fun i _ => (h i).2

#print axioms allAveraged

/-- Extended variation on an open set. The value is infinite for
unbounded tests, without any need to choose a derivative beforehand. -/
def cost (s : ℝ) (f : Space n → ℝ) (U : Set (Space n)) : ENNReal :=
  ⨆ a ∈ localTests s f U, ENNReal.ofReal a

theorem clip (x : ℝ) : x ≤ (ENNReal.ofReal x).toReal := by
  rcases le_total 0 x with h|h
  · exact (ENNReal.toReal_ofReal h).symm.le
  · exact h.trans ENNReal.toReal_nonneg

theorem costBound (h : cost s f U < ⊤) : BddAbove (localTests s f U) := by
  refine ⟨(cost s f U).toReal,?_⟩
  intro a ha
  exact (clip _).trans (ENNReal.toReal_mono h.ne
    (le_iSup₂_of_le a ha le_rfl))

theorem costValue (hD : Polar s f D) (hU : IsOpen U) : cost s f U = D.variation U := by
  have hi := hD.1
  obtain ⟨hb,he⟩ := openMass hD hU
  refine le_antisymm (iSup₂_le fun a h => ?_) ?_
  · have hle := ENNReal.ofReal_le_ofReal ((le_csSup hb h).trans_eq he)
    exact hle.trans_eq (ENNReal.ofReal_toReal (measure_ne_top D.variation U))
  · by_cases h : cost s f U < ⊤
    · have h' : sSup (localTests s f U) ≤ (cost s f U).toReal :=
        csSup_le ⟨0,localZero s f U⟩ fun a ha => (clip _).trans
          (ENNReal.toReal_mono h.ne (le_iSup₂_of_le a ha le_rfl))
      rw [he] at h'
      exact (ENNReal.toReal_le_toReal (measure_ne_top _ _) h.ne).mp h'
    · exact le_top.trans (not_lt.mp h)

theorem aboveRight [NeZero n] (hs : 0 < s) (hs' : s < 1) (hf : Integrable f)
    (hd : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ) (t : ℝ) :
    Tendsto (fun y => ∫ x, above f y x * div s φ x) (𝓝[>] t)
      (𝓝 (∫ x, above f t x * div s φ x)) := by
  have h := (divergenceBounds hs hs' hd hc).1
  refine tendsto_integral_filter_of_dominated_convergence (fun x => ‖div s φ x‖)
    (Eventually.of_forall ?_) (Eventually.of_forall ?_) h.norm ?_
  · intro y
    have hm : NullMeasurableSet {x | y < f x} volume :=
      hf.aemeasurable.nullMeasurable measurableSet_Ioi
    exact (aestronglyMeasurable_const.indicator₀ hm).mul h.1
  · intro y
    filter_upwards with x
    by_cases hx : y < f x <;> simp [above,charField,hx]
  · filter_upwards with x
    apply tendsto_const_nhds.congr'
    by_cases hx : t < f x
    · filter_upwards [eventually_nhdsWithin_of_eventually_nhds (gt_mem_nhds hx)] with y hy
      simp [above,charField,hx,hy]
    · filter_upwards [self_mem_nhdsWithin] with y hy
      have hy' : ¬y < f x := not_lt.mpr ((le_of_not_gt hx).trans (le_of_lt hy))
      simp [above,charField,hx,hy']

theorem costMeasurable [NeZero n] (hs : 0 < s) (hs' : s < 1) (hf : Integrable f)
    (U : Set (Space n)) : Measurable (fun t => cost s (above f t) U) := by
  refine measurable_of_Ioi fun a => MeasurableSet.of_mem_nhdsGT ?_
  intro t ht
  change a < cost s (above f t) U at ht
  simp only [cost,lt_iSup_iff] at ht
  obtain ⟨_,⟨φ,hd,hc,hsu,hb,rfl⟩,hlt⟩ := ht
  have h := ENNReal.tendsto_ofReal (aboveRight hs hs' hf hd hc t)
  filter_upwards [h.eventually (lt_mem_nhds hlt)] with y hy
  change a < cost s (above f y) U
  exact lt_of_lt_of_le hy (le_iSup₂_of_le _ ⟨φ,hd,hc,hsu,hb,rfl⟩ le_rfl)

#print axioms costMeasurable

theorem existsAbove [NeZero n] (hs : 0 < s) (hs' : s < 1) (hf : Integrable f)
    (t : ℝ) (h : cost s (above f t) univ < ⊤) :
    ∃ D, Polar s (above f t) D := by
  have hm : NullMeasurableSet {x | t < f x} volume :=
    hf.aemeasurable.nullMeasurable measurableSet_Ioi
  obtain ⟨B,_,hB,he⟩ := hm.exists_measurable_superset_ae_eq
  have hc (φ : Space n → Space n) :
      (∫ x, charField B x * div s φ x) = ∫ x, above f t x * div s φ x := by
    apply integral_congr_ae
    filter_upwards [he] with x hx
    by_cases h' : x ∈ B <;> simp [above,charField,h',← hx]
  have hb : BddAbove (localTests s (charField B) univ) := by
    simp only [localTests,hc]
    exact costBound h
  obtain ⟨ρ,hρ,v,hv⟩ := regionRepresentation hs hs' hB hb
  have hr : represents s (above f t) ρ v := by
    refine ⟨hv.1,?_⟩
    intro φ hd hc'
    rw [← hc]
    exact hv.2 φ hd hc' (subset_univ _)
  exact ⟨_,polarOfRepresentation hr⟩

open Classical in
/-- Choose the unique derivative when it exists, using zero at the
exceptional levels. The exceptional set is null under (3.12). -/
def family (s : ℝ) (f : Space n → ℝ) (t : ℝ) : VectorMeasure (Space n) (Space n) :=
  if h : ∃ D, Polar s (above f t) D then h.choose else 0

theorem familyPolar [NeZero n] (hs : 0 < s) (hs' : s < 1) (hf : Integrable f)
    (t : ℝ) (ht : cost s (above f t) univ < ⊤) :
    Polar s (above f t) (family s f t) := by
  have h := existsAbove hs hs' hf t ht
  rw [family,dite_eq_left h]
  exact h.choose_spec

theorem familyFinite (s : ℝ) (f : Space n → ℝ) (t : ℝ) :
    IsFiniteMeasure (family s f t).variation := by
  unfold family
  split
  · next h => exact h.choose_spec.1
  · rw [VectorMeasure.variation_zero]
    infer_instance

theorem familyOpen [NeZero n] (hs : 0 < s) (hs' : s < 1) (hf : Integrable f)
    (hU : IsOpen U) : Measurable (fun t => (family s f t).variation U) := by
  let A := {t | cost s (above f t) univ < ⊤}
  have hm : MeasurableSet A := measurableSet_lt (costMeasurable hs hs' hf univ) measurable_const
  have he : (fun t => (family s f t).variation U) =
      A.indicator (fun t => cost s (above f t) U) := by
    ext t
    by_cases ht : t ∈ A
    · rw [indicator_of_mem ht]
      exact (costValue (familyPolar hs hs' hf t ht) hU).symm
    · have h : ¬∃ D, Polar s (above f t) D := by
        rintro ⟨D,hD⟩
        apply ht
        have hi := hD.1
        exact (costValue hD isOpen_univ).trans_lt (measure_lt_top _ _)
      simp only [indicator_of_notMem ht,family,dite_eq_right h,VectorMeasure.variation_zero]
      rfl
  rw [he]
  exact (costMeasurable hs hs' hf U).indicator hm

#print axioms familyOpen

theorem familyMeasurable [NeZero n] (hs : 0 < s) (hs' : s < 1) (hf : Integrable f) :
    Measurable (fun t => (family s f t).variation) := by
  apply Measure.measurable_of_measurable_coe
  refine MeasurableSpace.induction_on_inter
    (C:=fun A _ => Measurable (fun t => (family s f t).variation A))
    BorelSpace.measurable_eq isPiSystem_isOpen
    (familyOpen hs hs' hf isOpen_empty) (fun _ h => familyOpen hs hs' hf h) ?_ ?_
  · intro A hA h
    have he (t : ℝ) : (family s f t).variation Aᶜ =
        (family s f t).variation univ - (family s f t).variation A := by
      have hi := familyFinite s f t
      exact measure_compl hA (measure_ne_top _ _)
    simp only [he]
    exact (familyOpen hs hs' hf isOpen_univ).sub h
  · intro W hd hm h
    simp only [measure_iUnion hd hm]
    exact Measurable.tsum h

#print axioms familyMeasurable

-- claim: C10-t3-11@1
/-- Theorem 3.11, p. 19, (3.12)–(3.14). Starting only from fractional
BV and a finite integral of the extended perimeter of the superlevel
sets, construct their derivative measures a.e. The vector equality
holds on every Borel set by a Bochner integral. The scalar inequality
is an order relation of measures, with the right side formed by
integrating the measurable family of total variations. -/
theorem coarea [NeZero n] (hs : 0 < s) (hs' : s < 1)
    (hf : Integrable f) (hb : BddAbove (tests s f))
    (h : (∫⁻ t, cost s (above f t) univ) < ⊤) :
    ∃ D : VectorMeasure (Space n) (Space n),
    ∃ V : ℝ → VectorMeasure (Space n) (Space n),
      Polar s f D ∧ (∀ᵐ t, Polar s (above f t) (V t)) ∧
      Measurable (fun t => (V t).variation) ∧
      (∀ A : Set (Space n), MeasurableSet A →
        Integrable (fun t => V t A) ∧ D A = ∫ t, V t A) ∧
      D.variation ≤ volume.bind (fun t => (V t).variation) := by
  obtain ⟨D,hD,_⟩ := uniqueDerivative hs hs' hf hb
  let V := family s f
  have hm := costMeasurable hs hs' hf univ
  have hv : ∀ᵐ t, Polar s (above f t) (V t) :=
    (ae_lt_top hm h.ne).mono (familyPolar hs hs' hf)
  have hi : Integrable (fun t => (V t).variation.real univ) := by
    apply (integrable_toReal_of_lintegral_ne_top hm.aemeasurable h.ne).congr
    filter_upwards [hv] with t ht
    rw [costValue ht isOpen_univ]
    rfl
  have ha {A : Set (Space n)} (hA : MeasurableSet A) :=
    allAveraged hs hs' hf hD hv hi hA
  have hV : Measurable (fun t => (V t).variation) := familyMeasurable hs hs' hf
  refine ⟨D,V,hD,hv,hV,fun _ hA => ha hA,?_⟩
  apply VectorMeasure.variation_le_of_forall_eNorm_le
  intro A hA
  rw [(ha hA).2,Measure.bind_apply hA hV.aemeasurable]
  exact (eNorm_integral_le_lintegral_eNorm _).trans
    (lintegral_mono fun t => (V t).eNorm_measure_le_variation A)

#print axioms coarea

end Layers

end NonLocalLib.Application.C10
