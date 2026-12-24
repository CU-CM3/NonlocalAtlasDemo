module

public import NonLocalLib.Application.F5Marginal
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section

/-!
# F5 · horizontal threshold sets

Each threshold between zero and twice the window length is an admissible
competitor on the base. Their directed perimeter integrates to the
positive part of the increment of the vertical profile.
-/

namespace NonLocalLib.Application.F5Layer
open MeasureTheory Set Filter Topology NonLocalLib.Application.F5 NonLocalLib.Application.F5Vertical
open NonLocalLib.Application.F5Marginal
open scoped ENNReal Classical

variable {n : ℕ} [NeZero n] {s L : ℝ}
local notation "R" => Space n
local notation "ν" => Measure.prod (volume : Measure R) (volume : Measure R)
variable {B E F : Set (Space n)} {C : Set (Space n × ℝ)} {f : Space n → ℝ}

def optimal (s : ℝ) (B E : Set R) :=
  ∀ F, MeasurableSet F → (∀ x ∉ B, x ∈ F ↔ x ∈ E) → perimeter s B E ≤ perimeter s B F

def level (f : R → ℝ) (q : ℝ) := {x | q < f x}

omit [NeZero n] in
theorem touches_meas (hb : MeasurableSet B) :
    MeasurableSet {p | touches B p} :=
  (measurable_fst hb).union (measurable_snd hb)

omit [NeZero n] in
theorem inc_meas (s : ℝ) (hb : MeasurableSet B) (hf : Measurable f) :
    Measurable (increment s B f) := by
  have h : Measurable (rise B f) :=
    Measurable.ite (touches_meas hb)
      (((hf.comp measurable_fst).sub (hf.comp measurable_snd)).max measurable_const) measurable_const
  unfold increment weight
  fun_prop

omit [NeZero n] in
theorem level_meas (s : ℝ) (hb : MeasurableSet B) (hf : Measurable f) :
    Measurable (fun z : ℝ × (R × R) => pairs s B (level f z.1) z.2) := by
  let A : Set (ℝ × (R × R)) := {z | z.1 < f z.2.1 ∧
      ¬z.1 < f z.2.2 ∧ touches B z.2}
  have ha : MeasurableSet A :=
    (measurableSet_lt measurable_fst (hf.comp measurable_snd.fst)).inter
      ((measurableSet_lt measurable_fst (hf.comp measurable_snd.snd)).compl.inter
        (measurable_snd (touches_meas hb)))
  have hm : Measurable (fun z : ℝ × (R × R) => weight n s ‖z.2.1-z.2.2‖) := by
    unfold weight
    fun_prop
  exact hm.indicator ha

omit [NeZero n] in
theorem level_cost (s : ℝ) (B : Set R) (h₀ : ∀ x, 0 ≤ f x)
    (h₁ : ∀ x, f x ≤ 2*L) (p : R × R) :
    (∫⁻ q in Ico 0 (2*L), pairs s B (level f q) p) = increment s B f p := by
  have eq (q : ℝ) : pairs s B (level f q) p =
      (Ico (f p.2) (f p.1)).indicator
        (fun _ => if touches B p then weight n s ‖p.1-p.2‖ else 0) q := by
    by_cases ht : p.1 ∈ B ∨ p.2 ∈ B
    · by_cases hx : q < f p.1 <;> by_cases hy : f p.2 ≤ q <;>
        simp [indicator,pairs,level,weight,touches,ht,hx,hy,not_lt]
    simp [indicator,pairs,level,touches,ht]
  have hi : Ico (f p.2) (f p.1) ⊆ Ico 0 (2*L) :=
    Ico_subset_Ico (h₀ _) (h₁ _)
  simp_rw [eq]
  rw [lintegral_indicator_const measurableSet_Ico,Measure.restrict_apply measurableSet_Ico,
    inter_eq_self_of_subset_left hi,Real.volume_Ico]
  unfold increment rise
  split
  · rw [ENNReal.ofReal_max, ENNReal.ofReal_zero,max_eq_left
      (show 0 ≤ ENNReal.ofReal (f p.1 - f p.2) from bot_le)]
  simp

omit [NeZero n] in
theorem coarea (s : ℝ) (hb : MeasurableSet B) (hf : Measurable f)
    (h₀ : ∀ x, 0 ≤ f x) (h₁ : ∀ x, f x ≤ 2*L) :
    (∫⁻ q in Ico 0 (2*L), perimeter s B (level f q)) = ∫⁻ p, increment s B f p ∂ν := by
  unfold perimeter
  rw [lintegral_lintegral_swap (level_meas s hb hf).aemeasurable]
  exact lintegral_congr (level_cost s B h₀ h₁)

omit [NeZero n] in
theorem base_compare (hl : 0 < L) (hb : MeasurableSet B)
    (he : MeasurableSet E) (hc : MeasurableSet C)
    (ext : ∀ p ∉ box B L, p ∈ C ↔ p.1 ∈ E) (h : optimal s B E) :
    ENNReal.ofReal (2*L) * perimeter s B E ≤
      ∫⁻ p, increment s B (profile L E C) p ∂ν := by
  have hm := profile_meas L he hc
  rw [← coarea s hb hm (profile_nn hl E C) (profile_le hl hc E)]
  have hi : (∫⁻ _ in Ico 0 (2*L), perimeter s B E) = ENNReal.ofReal (2*L)*perimeter s B E := by
    rw [setLIntegral_const,Real.volume_Ico,sub_zero,mul_comm]
  rw [← hi]
  refine setLIntegral_mono' measurableSet_Ico fun q hq => h _ (measurableSet_lt measurable_const hm) ?_
  intro x hx
  change q < profile L E C x ↔ _
  rw [profile_out hl ext hx,bit_eq]
  by_cases he' : x ∈ E
  · simp [he',hq.2]
  simp [he',hq.1.not_gt]

theorem off : ∀ᵐ p : R × R ∂ν, p.1 ≠ p.2 := by
  have hm : MeasurableSet {p : R × R | p.1 ≠ p.2} :=
    (measurableSet_eq_fun measurable_fst measurable_snd).compl
  rw [Measure.ae_prod_iff_ae_ae hm]
  exact Eventually.of_forall fun x => (Measure.ae_ne _ x).mono fun _ h => Ne.symm h

theorem between (hs : 0 < s) (hl : 0 < L) (B E : Set R) :
    mass n s * (ENNReal.ofReal L * perimeter s B E) ≤ perimeterUp s B L (column E) ∧
    perimeterUp s B L (column E) ≤ mass n s * (ENNReal.ofReal (2*L) * perimeter s B E) := by
  unfold perimeterUp perimeter
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    ← lintegral_const_mul' _ _ (mass_finite n hs),
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    ← lintegral_const_mul' _ _ (mass_finite n hs)]
  exact ⟨lintegral_mono_ae (off.mono fun _ hp => (row_between s B E hl hp).1),
    lintegral_mono_ae (off.mono fun _ hp => (row_between s B E hl hp).2)⟩

theorem forward (hs : 0 < s) (hl : 0 < L) (hb : MeasurableSet B)
    (he : MeasurableSet E) (hc : MeasurableSet C)
    (ext : ∀ p ∉ box B L, p ∈ C ↔ p.1 ∈ E)
    (hi : perimeter s B E ≠ ∞) (h : optimal s B E) :
    perimeterUp s B L (column E) ≤ perimeterUp s B L C := by
  have hm : Measurable (fun p => mass n s * increment s B (profile L E C) p) :=
    measurable_const.mul (inc_meas s hb (profile_meas L he hc))
  have hk : Measurable (fun p => mass n s * (ENNReal.ofReal (2*L) * pairs s B E p)) :=
    measurable_const.mul (measurable_const.mul (pairMeasurable s hb he))
  have H := lintegral_mono_ae (off.mono fun _ hp => row_compare s hl hc ext hp)
  rw [lintegral_add_right _ hm, lintegral_add_right _ hk,
    lintegral_const_mul' _ _ (mass_finite n hs),lintegral_const_mul' _ _ (mass_finite n hs),
    lintegral_const_mul' _ _ ENNReal.ofReal_ne_top] at H
  have hf := ENNReal.mul_ne_top (mass_finite n hs)
    (ENNReal.mul_ne_top (ENNReal.ofReal_ne_top (r := 2*L)) hi)
  exact (ENNReal.add_le_add_iff_right hf).mp ((add_le_add le_rfl
    (mul_le_mul_right (base_compare hl hb he hc ext h) _)).trans H)

theorem trial_bound (hs : 0 < s) (hl : 0 < L) (hb : MeasurableSet B)
    (he : MeasurableSet E) (hf : MeasurableSet F) :
    perimeterUp s B L (trial L E F) ≤
      mass n s * (ENNReal.ofReal L * perimeter s B F) + moment n s * ∫⁻ p, error s L B p ∂ν := by
  have hk : Measurable (fun p => mass n s * (ENNReal.ofReal L * pairs s B F p)) :=
    measurable_const.mul (measurable_const.mul (pairMeasurable s hb hf))
  have H := lintegral_mono_ae (off.mono fun _ hp => row_reverse s B hl he hf hp)
  rw [lintegral_add_left hk, lintegral_const_mul' _ _ (mass_finite n hs),
    lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    lintegral_const_mul' _ _ (moment_finite hs)] at H
  exact H

end NonLocalLib.Application.F5Layer
