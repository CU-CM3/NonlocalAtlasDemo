module

public import NonLocalLib.Application.C10
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# C10 · Distributional tests, strict convergence and indicators

Comi and Stefani, arXiv:1809.08575v5 (2019), Sections 3 and 4.
The test supremum is real and is used with an explicit boundedness certificate.
-/

@[expose] public section

open MeasureTheory Filter Topology Set NonLocalLib.Kernel.Fractional NonLocalLib.Kernel.Translation
open scoped RealInnerProductSpace ContDiff NNReal ENNReal

noncomputable section

namespace NonLocalLib.Application.C10

variable {n : ℕ} {s : ℝ} {f : Space n → ℝ}

-- claim: C10-t3-2@1
/-- Theorem 3.2, measure-to-variation direction. Given the action of a finite
measure with a measurable polar field of norm at most one, the smooth unit
tests have supremum bounded by its mass. Construction of this representation
from bounded variation and equality on open sets remain separate. -/
theorem variationFromPolar (μ : Measure (Space n)) [IsFiniteMeasure μ]
    (θ : Space n → Space n) (hm : AEStronglyMeasurable θ μ)
    (hb : ∀ᵐ x ∂μ, ‖θ x‖ ≤ 1)
    (h : ∀ φ : Space n → Space n, ContDiff ℝ ∞ φ → HasCompactSupport φ →
      (∫ x, f x * div s φ x) = -(∫ x, ⟪φ x, θ x⟫ ∂μ)) :
    BddAbove (tests s f) ∧ sSup (tests s f) ≤ μ.real univ := by
  have bound : ∀ a ∈ tests s f, a ≤ μ.real univ := by
    rintro a ⟨φ, hd, hc, hn, rfl⟩
    rw [h φ hd hc]
    have hle : ∀ᵐ x ∂μ, ‖⟪φ x, θ x⟫‖ ≤ (1 : ℝ) := by
      filter_upwards [hb] with x hx
      exact (norm_inner_le_norm _ _).trans
        ((mul_le_mul (hn x) hx (norm_nonneg _) zero_le_one).trans_eq (one_mul _))
    have hi : Integrable (fun x => ⟪φ x, θ x⟫) μ :=
      (integrable_const (1 : ℝ)).mono' (hd.continuous.aestronglyMeasurable.inner hm) hle
    refine (neg_le_abs _).trans ?_
    rw [← Real.norm_eq_abs]
    exact (norm_integral_le_integral_norm _).trans
      ((integral_mono_ae hi.norm (integrable_const (1 : ℝ)) hle).trans_eq (by simp))
  exact ⟨⟨_, bound⟩, csSup_le (tests_nonempty s f) bound⟩

#print axioms variationFromPolar

-- claim: C10-t3-31@1
/-- Theorem 3.31, inclusion only. For a strongly measurable representative
with integrable fractional jumps, exhibit an L¹ weak gradient against all
smooth compactly supported tests. No strictness witness is asserted. -/
theorem weakGradientOfJumps [NeZero n] (hs : 0 < s) (hs' : s < 1)
    (hf : StronglyMeasurable f) (hi : Integrable f)
    (hj : Integrable (jump s f) (volume.prod volume)) :
    ∃ g : Space n → Space n, Integrable g ∧
      ∀ φ : Space n → Space n, ContDiff ℝ ∞ φ → HasCompactSupport φ →
        (∫ x, f x * div s φ x) = -(∫ x, ⟪φ x, g x⟫) := by
  have h := variationOfJumps hs hs' f hf hi hj
  refine ⟨grad s f, h.1, ?_⟩
  intro φ hd hc
  obtain ⟨L, hl⟩ := ContDiff.lipschitzWith_of_hasCompactSupport hc hd (by simp)
  obtain ⟨B, hb⟩ := hc.exists_bound_of_continuous hd.continuous
  exact h.2.2.2.2 φ L B hl hb

#print axioms weakGradientOfJumps

def charField (E : Set (Space n)) : Space n → ℝ := E.indicator (fun _ => (1 : ℝ))

-- claim: C10-t4-2@1
/-- Theorem 4.2, global formula in the integrable-jump case. On sets of finite
volume with integrable fractional indicator jumps, construct the density in
the Gauss–Green identity and bound the test supremum. General open domains and
the converse for singular measures are not covered. -/
theorem setFormula [NeZero n] (hs : 0 < s) (hs' : s < 1)
    {E : Set (Space n)} (hm : MeasurableSet E) (hv : volume E ≠ ⊤)
    (hj : Integrable (jump s (charField E)) (volume.prod volume)) :
    BddAbove (tests s (charField E)) ∧ Integrable (grad s (charField E)) ∧
    ∀ φ : Space n → Space n, ContDiff ℝ ∞ φ → HasCompactSupport φ →
      (∫ x in E, div s φ x) = -(∫ x, ⟪φ x, grad s (charField E) x⟫) := by
  have hi : Integrable (charField E) :=
    (integrable_indicator_iff hm).mpr (integrableOn_const hv)
  have h := variationOfJumps hs hs' (charField E) (stronglyMeasurable_const.indicator hm) hi hj
  refine ⟨h.2.2.1, h.1, ?_⟩
  intro φ hd hc
  obtain ⟨L, hl⟩ := ContDiff.lipschitzWith_of_hasCompactSupport hc hd (by simp)
  obtain ⟨B, hb⟩ := hc.exists_bound_of_continuous hd.continuous
  rw [← h.2.2.2.2 φ L B hl hb, ← integral_indicator hm]
  apply integral_congr_ae
  filter_upwards with x
  by_cases hx : x ∈ E <;> simp [charField, hx]

#print axioms setFormula

-- claim: C10-t4-4@1
/-- Theorem 4.4, reduction to the critical Sobolev inequality of Theorem 3.9.
The Sobolev estimate at order s remains a hypothesis. The perimeter is the
global test supremum and the displayed power of volume is derived here. -/
theorem volumeFromSobolev (hd : 2 ≤ n) (hs : 0 < s) (hs' : s < 1)
    {C : ℝ} (hSob : ∀ u : Space n → ℝ, Integrable u → BddAbove (tests s u) →
      (∫ x, |u x| ^ ((n : ℝ) / (n - s))) ^ (((n : ℝ) - s) / n) ≤ C * sSup (tests s u))
    {E : Set (Space n)} (hm : MeasurableSet E) (hv : volume E ≠ ⊤)
    (hp : BddAbove (tests s (charField E))) :
    volume.real E ^ (((n : ℝ) - s) / n) ≤ C * sSup (tests s (charField E)) := by
  have hn : (2 : ℝ) ≤ n := by exact_mod_cast hd
  have hpos : 0 < (n : ℝ) / (n - s) := div_pos (by linarith) (by linarith)
  have hi : Integrable (charField E) :=
    (integrable_indicator_iff hm).mpr (integrableOn_const hv)
  refine le_trans (le_of_eq ?_) (hSob (charField E) hi hp)
  have eq : (fun x => |charField E x| ^ ((n : ℝ) / (n - s))) = charField E := by
    funext x
    by_cases hx : x ∈ E <;> simp [charField, hx, Real.zero_rpow hpos.ne']
  rw [eq]
  simp [charField, integral_indicator_const _ hm]

#print axioms volumeFromSobolev

/-- A single integrable radial majorant controls the action of each chosen test. -/
theorem testControl [NeZero n] (hs : 0 < s) (hs' : s < 1)
    {φ : Space n → Space n} (hd : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ)
    (hb : ∀ x, ‖φ x‖ ≤ 1) :
    ∃ B : ℝ, (∀ x, ‖div s φ x‖ ≤ B) ∧
      ∀ u : Space n → ℝ, Integrable u → Integrable (fun x => u x * div s φ x) := by
  obtain ⟨L, hl⟩ := ContDiff.lipschitzWith_of_hasCompactSupport hc hd (by simp)
  have ha := (normalization_pos n hs hs').le
  let d := fun z : Space n => majorant (Module.finrank ℝ (Space n)) (normalization n s) s L 1 ‖z‖
  have hi : Integrable d := majorant_integrable hs hs' _ _ _
  have hdom := majorizes ha hs hl hb
  have hm := hd.continuous.stronglyMeasurable
  have hk := measurable_kernel (E := Space n) (normalization n s) s
  refine ⟨∫ z, d z, ?_, ?_⟩
  · intro x
    have ht := trace_integrable hm hk hi hdom x
    refine (norm_integral_le_integral_norm _).trans (integral_mono ht.norm hi ?_)
    exact fun z => (norm_inner_le_norm _ _).trans (hdom x z)
  · intro u hu
    have ht := (test_integrable hu hm hk hi hdom).integral_prod_left
    simpa only [div, divergence, integral_const_mul] using ht

theorem testConvergence [NeZero n] (hs : 0 < s) (hs' : s < 1)
    {φ : Space n → Space n} (hd : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ)
    (hb : ∀ x, ‖φ x‖ ≤ 1) {u : ℕ → Space n → ℝ}
    (hf : Integrable f) (hu : ∀ k, Integrable (u k))
    (ht : Tendsto (fun k => ∫ x, ‖u k x - f x‖) atTop (𝓝 0)) :
    Tendsto (fun k => ∫ x, u k x * div s φ x) atTop (𝓝 (∫ x, f x * div s φ x)) := by
  obtain ⟨B, hB, h⟩ := testControl hs hs' hd hc hb
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hm := ht.mul_const B
  rw [zero_mul] at hm
  refine squeeze_zero (fun _ => norm_nonneg _) (fun k => ?_) hm
  rw [← integral_sub (h _ (hu k)) (h _ hf), ← integral_mul_const]
  refine (norm_integral_le_integral_norm _).trans (integral_mono
    ((h _ (hu k)).sub (h _ hf)).norm (((hu k).sub hf).norm.mul_const B) ?_)
  intro x
  simp only [← sub_mul, norm_mul]
  exact mul_le_mul_of_nonneg_left (hB x) (norm_nonneg _)

-- claim: C10-t3-7@1
/-- Theorem 3.7, convergence of total variations. The smooth approximants,
their L¹ convergence and the upper variation bound are inputs. Passing the
fractional divergence pairing to the limit yields the opposite inequality
and hence strict convergence of the real test suprema. -/
theorem strictConvergence [NeZero n] (hs : 0 < s) (hs' : s < 1)
    {u : ℕ → Space n → ℝ} (hf : Integrable f) (hu : ∀ k, Integrable (u k))
    (ht : Tendsto (fun k => ∫ x, ‖u k x - f x‖) atTop (𝓝 0))
    (hbu : ∀ k, BddAbove (tests s (u k)))
    (hupper : ∀ k, sSup (tests s (u k)) ≤ sSup (tests s f)) :
    Tendsto (fun k => sSup (tests s (u k))) atTop (𝓝 (sSup (tests s f))) := by
  apply tendsto_order.mpr
  constructor
  · intro a ha
    obtain ⟨v, ⟨φ, hd, hc, hb, rfl⟩, hv⟩ := exists_lt_of_lt_csSup (tests_nonempty s f) ha
    filter_upwards [(testConvergence hs hs' hd hc hb hf hu ht).eventually (lt_mem_nhds hv)] with k hk
    exact lt_of_lt_of_le hk (le_csSup (hbu k) ⟨φ, hd, hc, hb, rfl⟩)
  · intro a ha
    exact Eventually.of_forall fun k => lt_of_le_of_lt (hupper k) ha

#print axioms strictConvergence

-- claim: C10-t3-11@1
/-- Theorem 3.11 for nonnegative functions, at the level of global test
suprema. A supplied integrable function P bounds each positive superlevel
test. The layer formula and integrability needed for Fubini are proved below.
Local variation measures and signed data are not treated. -/
theorem layerBound [NeZero n] (hs : 0 < s) (hs' : s < 1)
    (hf : Integrable f) (hm : Measurable f) (hn : ∀ x, 0 ≤ f x)
    {P : ℝ → ℝ} (hi : IntegrableOn P (Ioi 0))
    (hp : ∀ t > 0, ∀ a ∈ tests s (charField {x | t < f x}), a ≤ P t) :
    BddAbove (tests s f) ∧ sSup (tests s f) ≤ ∫ t in Ioi 0, P t := by
  have bound : ∀ a ∈ tests s f, a ≤ ∫ t in Ioi 0, P t := by
    rintro a ⟨φ, hd, hc, hb, rfl⟩
    obtain ⟨_, _, hu⟩ := testControl hs hs' hd hc hb
    let D := div s φ
    let F := fun (x : Space n) (t : ℝ) => (Ioo 0 (f x)).indicator (fun _ => D x) t
    have hmeas : StronglyMeasurable D := by
      have hK := measurable_kernel (E := Space n) (normalization n s) s
      have hφ := hd.continuous.stronglyMeasurable
      have ht : StronglyMeasurable (Function.uncurry (trace (kernel (normalization n s) s) φ)) :=
        ((hφ.comp_measurable (measurable_fst.add measurable_snd)).sub
          (hφ.comp_measurable measurable_fst)).inner (hK.comp_measurable measurable_snd)
      exact ht.integral_prod_right
    have hfm : StronglyMeasurable (Function.uncurry F) := by
      have hset : MeasurableSet {p : Space n × ℝ | p.2 ∈ Ioo 0 (f p.1)} :=
        (measurableSet_lt measurable_const measurable_snd).inter
          (measurableSet_lt measurable_snd (hm.comp measurable_fst))
      exact (hmeas.comp_measurable measurable_fst).indicator hset
    have hvol (x : Space n) : volume.real (Ioo 0 (f x)) = f x := by
      rw [Measure.real_def, Real.volume_Ioo, sub_zero, ENNReal.toReal_ofReal (hn x)]
    have hint : Integrable (Function.uncurry F) (volume.prod volume) := by
      apply (integrable_prod_iff hfm.aestronglyMeasurable).mpr
      constructor
      · filter_upwards with x
        exact (integrable_indicator_iff measurableSet_Ioo).mpr
          (integrableOn_const (C := D x) (μ := volume) (s := Ioo 0 (f x))
            (by rw [Real.volume_Ioo]; exact ENNReal.ofReal_ne_top))
      · apply (hu f hf).norm.congr
        filter_upwards with x
        simp only [Function.uncurry_apply_pair, F, norm_indicator_eq_indicator_norm,
          integral_indicator_const _ measurableSet_Ioo, hvol, smul_eq_mul,
          norm_mul, Real.norm_of_nonneg (hn x), D]
    have heq : (∫ x, f x * div s φ x) = ∫ t, ∫ x, F x t := by
      rw [← integral_integral_swap hint]
      apply integral_congr_ae
      filter_upwards with x
      rw [show (∫ t, F x t) = f x * D x by
        simp only [F, integral_indicator_const _ measurableSet_Ioo, hvol, smul_eq_mul]]
    rw [heq, ← integral_indicator measurableSet_Ioi]
    refine integral_mono hint.integral_prod_right
      ((integrable_indicator_iff measurableSet_Ioi).mpr hi) ?_
    intro t
    by_cases ht : 0 < t
    · rw [indicator_of_mem ht]
      apply hp t ht
      refine ⟨φ, hd, hc, hb, ?_⟩
      apply integral_congr_ae
      filter_upwards with x
      by_cases hx : t < f x <;> simp [F, charField, hx, ht, D]
    · have ht' : t ∉ Ioi 0 := ht
      simp [F, ht', ht]
  exact ⟨⟨_, bound⟩, csSup_le (tests_nonempty s f) bound⟩

#print axioms layerBound

-- claim: C10-t4-5@1
/-- Theorem 4.5, after extracting a local limit. For sets in one finite
volume region, turn convergence of indicators on that region into global
L¹ convergence and pass the uniform fractional perimeter bound to the
limit. Extraction and identification of a characteristic limit are inputs. -/
theorem commonRegion [NeZero n] (hs : 0 < s) (hs' : s < 1)
    {B E : Set (Space n)} {A : ℕ → Set (Space n)}
    (hm : MeasurableSet B) (hv : volume B ≠ ⊤)
    (hmE : MeasurableSet E) (hE : E ⊆ B)
    (hmA : ∀ k, MeasurableSet (A k)) (hA : ∀ k, A k ⊆ B)
    (ht : Tendsto (fun k => ∫ x in B, ‖charField (A k) x - charField E x‖) atTop (𝓝 0))
    {M : ℝ} (hp : ∀ k, ∀ a ∈ tests s (charField (A k)), a ≤ M) :
    Tendsto (fun k => ∫ x, ‖charField (A k) x - charField E x‖) atTop (𝓝 0) ∧
    BddAbove (tests s (charField E)) ∧ sSup (tests s (charField E)) ≤ M := by
  have global : Tendsto (fun k => ∫ x, ‖charField (A k) x - charField E x‖) atTop (𝓝 0) := by
    apply ht.congr'
    filter_upwards with k
    rw [← integral_indicator hm]
    apply integral_congr_ae
    filter_upwards with x
    by_cases hx : x ∈ B
    · exact indicator_of_mem hx _
    · have h₁ : x ∉ A k := fun h => hx (hA k h)
      have h₂ : x ∉ E := fun h => hx (hE h)
      simp [charField, hx, h₁, h₂]
  have iE : Integrable (charField E) :=
    (integrable_indicator_iff hmE).mpr (integrableOn_const (ne_top_of_le_ne_top hv (measure_mono hE)))
  have iA : ∀ k, Integrable (charField (A k)) := fun k =>
    (integrable_indicator_iff (hmA k)).mpr
      (integrableOn_const (ne_top_of_le_ne_top hv (measure_mono (hA k))))
  have bound : ∀ a ∈ tests s (charField E), a ≤ M := by
    rintro a ⟨φ, hd, hc, hb, rfl⟩
    exact le_of_tendsto (testConvergence hs hs' hd hc hb iE iA global)
      (Eventually.of_forall fun k => hp k _ ⟨φ, hd, hc, hb, rfl⟩)
  exact ⟨global, ⟨_, bound⟩, csSup_le (tests_nonempty s (charField E)) bound⟩

#print axioms commonRegion

end NonLocalLib.Application.C10
