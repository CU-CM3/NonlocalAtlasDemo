module

public import NonLocalLib.Application.C10
public import NonLocalLib.Application.C10Ascoli
public import NonLocalLib.Application.C10Lebesgue
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

open MeasureTheory Filter Topology Set NonLocalLib.Application.C10.Average NonLocalLib.Application.C10.Inversion NonLocalLib.Kernel.LocalFatou NonLocalLib.Kernel.Increment Metric
open scoped RealInnerProductSpace ContDiff NNReal

noncomputable section

namespace NonLocalLib.Application.C10

namespace Compact

variable {n : ℕ} {f : Space n → ℝ} {u : ℕ → Space n → ℝ}
  {s M R : ℝ} {A : Set (Space n)}

open NonLocalLib.Application.C10.Derivative NonLocalLib.Application.C10.Lebesgue

variable {E : ℕ → Set (Space n)}

theorem perimeterValues (s : ℝ) {A : Set (Space n)} (h : NullMeasurableSet A volume) :
    perimeterTests s A univ = tests s (charField A) := by
  obtain ⟨B,_,hB,he⟩ := h.exists_measurable_superset_ae_eq
  have he' : perimeterTests s B univ = tests s (charField B) := by
    simp only [setValues hB,localTests,tests,subset_univ,true_and]
  simpa only [classTests he,tests,classAction he] using he'

theorem charEq {A F : Set (Space n)} (h : A =ᵐ[volume] F) :
    charField A =ᵐ[volume] charField F := by
  filter_upwards [h] with x hx
  by_cases h' : x ∈ A <;> simp [charField,h',← hx]

theorem charBound {A B : Set (Space n)} (hA : NullMeasurableSet A volume)
    (h : A ⊆ B) (hB : volume B ≠ ⊤) :
    Integrable (charField A) ∧ (∫ x, ‖charField A x‖) ≤ volume.real B := by
  obtain ⟨F,_,hF,he⟩ := hA.exists_measurable_superset_ae_eq
  have he' := measure_congr he
  have hi : Integrable (charField F) := (integrable_indicator_iff hF).mpr
    (integrableOn_const (he'.trans_ne (ne_top_of_le_ne_top hB (measure_mono h))))
  refine ⟨hi.congr (charEq he),?_⟩
  have he'' : (∫ x, ‖charField A x‖) = volume.real A := by
    rw [← integral_congr_ae (f:=fun x => ‖charField F x‖)
      ((charEq he).mono fun _ hx => congrArg norm hx)]
    simp only [charField,norm_indicator_eq_indicator_norm,integral_indicator hF,
      setIntegral_const,norm_one,smul_eq_mul,mul_one,Measure.real_def,he']
  exact he''.trans_le (measureReal_mono h hB)

theorem setSubsequence [NeZero n] (hs : 0 < s) (hs' : s < 1)
    (hmeas : ∀ j, NullMeasurableSet (E j) volume)
    (hsub : ∀ j, E j ⊆ ball 0 R)
    (hM : ∀ j, ∀ b ∈ tests s (charField (E j)), b ≤ M) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ F : Set (Space n),
      MeasurableSet F ∧ F ⊆ ball 0 R ∧
      L1On (volume.restrict (ball 0 R)) (fun j => charField (E (φ j))) (charField F) := by
  let B := ball (0:Space n) R
  let u j := charField (E j)
  have hi (j) := charBound (hmeas j) (hsub j) measure_ball_lt_top.ne
  have h (j) : Integrable (u j) ∧ BddAbove (tests s (u j)) ∧
      (∫ x, ‖u j x‖) + sSup (tests s (u j)) ≤ volume.real B + M :=
    ⟨(hi j).1,⟨M,hM j⟩,add_le_add (hi j).2 (csSup_le (tests_nonempty _ _) (hM j))⟩
  obtain ⟨φ,hφ,f,hf,hl⟩ := compactness hs hs' h
  have ht := hl B isBounded_ball
  have ht' : TendstoInMeasure (volume.restrict B) (u ∘ φ) atTop f :=
    tendstoInMeasure_of_tendsto_eLpNorm (p:=1) one_ne_zero ht
  obtain ⟨ψ,_,ha⟩ := ht'.exists_seq_tendsto_ae
  let g := hf.1.mk f
  have hg : Measurable g := hf.1.stronglyMeasurable_mk.measurable
  let F := B ∩ {x | g x = 1}
  have hF : MeasurableSet F := measurableSet_ball.inter (measurableSet_eq_fun hg measurable_const)
  have he : f =ᵐ[volume.restrict B] charField F := by
    filter_upwards [ha,ae_restrict_of_ae hf.1.ae_eq_mk,
      ae_restrict_mem (show MeasurableSet B from measurableSet_ball)] with x hx hx' hxB
    have hxg : f x = g x := hx'
    have h₀ : f x ∈ ({0,1} : Set ℝ) := by
      apply (show Set.Finite ({0,1} : Set ℝ) by simp).isClosed.mem_of_tendsto hx
      filter_upwards with i
      change charField (E (φ (ψ i))) x ∈ _
      by_cases h : x ∈ E (φ (ψ i)) <;> simp [charField,h]
    rcases h₀ with h₀|h₁
    · simp [F,charField,hxB,← hxg,h₀]
    · have h₀ : f x = 1 := h₁
      simp [F,charField,hxB,← hxg,h₀]
  refine ⟨φ,hφ,F,hF,inter_subset_left,?_⟩
  unfold L1On at *
  exact ht.congr' (Eventually.of_forall fun i =>
    eLpNorm_congr_ae ((EventuallyEq.rfl (f:=u (φ i))).sub he))

#print axioms setSubsequence

-- claim: C10-t4-5@1
/-- Theorem 4.5, pp. 32–33. A common bounding ball and a uniform
perimeter bound suffice. The subsequence converges in global L¹ to a
set in the same open ball, with the same perimeter upper bound.
Inputs can be Lebesgue measurable, without fixed Borel representatives. -/
theorem setCompactness [NeZero n] (hs : 0 < s) (hs' : s < 1)
    (hmeas : ∀ j, NullMeasurableSet (E j) volume)
    (hsub : ∀ j, E j ⊆ ball 0 R)
    (hM : ∀ j, BddAbove (perimeterTests s (E j) univ) ∧
      sSup (perimeterTests s (E j) univ) ≤ M) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ F : Set (Space n),
      MeasurableSet F ∧ F ⊆ ball 0 R ∧
      BddAbove (perimeterTests s F univ) ∧ sSup (perimeterTests s F univ) ≤ M ∧
      Tendsto (fun i => ∫ x, ‖charField (E (φ i)) x - charField F x‖) atTop (𝓝 0) := by
  have h (j) : ∀ b ∈ tests s (charField (E j)), b ≤ M := by
    rw [← perimeterValues _ (hmeas j)]
    exact fun _ hb => (le_csSup (hM j).1 hb).trans (hM j).2
  obtain ⟨φ,hφ,F,hF,hFB,hl⟩ := setSubsequence hs hs' hmeas hsub h
  let B := ball (0:Space n) R
  let u := fun i => charField (E (φ i))
  let f := charField F
  have hi : Integrable f := (charBound hF.nullMeasurableSet hFB measure_ball_lt_top.ne).1
  have hu (i) : Integrable (u i) :=
    (charBound (hmeas (φ i)) (hsub (φ i)) measure_ball_lt_top.ne).1
  have ht : Tendsto (fun i => ∫ x, ‖u i x - f x‖) atTop (𝓝 0) := by
    unfold L1On at hl
    have he := ENNReal.tendsto_toReal ENNReal.zero_ne_top |>.comp hl
    rw [ENNReal.toReal_zero] at he
    apply he.congr'
    filter_upwards with i
    change (eLpNorm (u i - f) 1 (volume.restrict B)).toReal = _
    have hB : MeasurableSet B := measurableSet_ball
    have h' : B.indicator (u i - f) = u i - f := by
      funext x
      by_cases hx : x ∈ B
      · exact indicator_of_mem hx _
      · have he' : x ∉ E (φ i) := fun h => hx (hsub _ h)
        have hf' : x ∉ F := fun h => hx (hFB h)
        simp [hx,u,f,charField,he',hf']
    rw [← eLpNorm_indicator_eq_eLpNorm_restrict hB.nullMeasurableSet,h',
      eLpNorm_one_eq_lintegral_eNorm ((hu i).sub hi).1]
    exact (integral_norm_eq_lintegral_eNorm ((hu i).sub hi).1).symm
  have hb : ∀ b ∈ tests s f, b ≤ M := by
    rintro _ ⟨ψ,hd,hc,hb,rfl⟩
    exact le_of_tendsto (testConvergence hs hs' hd hc hb hi hu ht)
      (Eventually.of_forall fun i => h (φ i) _ ⟨ψ,hd,hc,hb,rfl⟩)
  refine ⟨φ,hφ,F,hF,hFB,?_⟩
  rw [perimeterValues s hF.nullMeasurableSet]
  exact ⟨⟨M,hb⟩,csSup_le (tests_nonempty _ _) hb,ht⟩

#print axioms setCompactness

end Compact

end NonLocalLib.Application.C10
