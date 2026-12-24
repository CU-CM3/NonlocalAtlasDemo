module

public import NonLocalLib.Kernel.Smoothing
public import NonLocalLib.Kernel.DoubleWell
public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FunProp

/-!
# Du–Yang, 2016, §4.4

Use a bounded measurable representative of the periodic steady field on ℝ.
The equation is pointwise. The density is extended by zero, and average
uses the full line. The proof spells out the neighbourhood actually needed
to compare both translated integration windows.
-/

public section
namespace NonLocalLib.Application.S02
open Set MeasureTheory Filter Topology Real NonLocalLib.Kernel.Smoothing

-- claim: S02-proposition-6@1
/-- Continuity at and above the mass threshold in (4.6). We prove convolution
smoothing without assuming the field continuous. The integrable kernel must
be continuous almost everywhere, as for the truncated power law. A bounded
measurable pointwise solution of the steady identity is the input. -/
theorem steadyContinuous {k u : ℝ → ℝ} {B ε : ℝ}
    (hk : Integrable k) (hc : ∀ᵐ s ∂volume, ContinuousAt k s)
    (hu : Measurable u) (hb : ∀ y, |u y| ≤ B)
    (threshold : 1 ≤ ε ^ 2 * ∫ s, k s)
    (steady : ∀ x, u x ^ 3 + (ε ^ 2 * (∫ s, k s) - 1) * u x = ε ^ 2 * average k u x) :
    Continuous u := by
  have h := continuous_average hk hc hu.aestronglyMeasurable (B := B)
    (.of_forall fun y => by simpa only [Real.norm_eq_abs] using hb y)
  apply NonLocalLib.Kernel.DoubleWell.continuous_of_cubic (sub_nonneg.mpr threshold) u
  simp_rw [steady]
  exact continuous_const.mul h
#print axioms steadyContinuous

/-- The positive branch is separated from zero. Its limit requires no
a priori existence of the one-sided limit of the field. -/
theorem positiveBranch {X : Type*} {l : Filter X} {u f : X → ℝ} {D : ℝ}
    (hD : 0 < D) (hf : Tendsto f l (𝓝 0))
    (h : ∀ᶠ x in l, 0 < u x ∧ 0 ≤ f x ∧ u x ^ 3 - D * u x = f x) :
    Tendsto u l (𝓝 (√D)) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  filter_upwards [h, hf.eventually (gt_mem_nhds (mul_pos hD hε))] with x h₁ h₂
  obtain ⟨hp, h0, eq⟩ := h₁
  have hs : D ≤ u x ^ 2 := by
    apply le_of_mul_le_mul_right _ hp
    nlinarith only [eq, h0]
  have hroot : √D ≤ u x := (Real.sqrt_le_iff).mpr ⟨hp.le, hs⟩
  have hh : D ≤ u x * (u x + √D) := by
    nlinarith only [hs, mul_nonneg hp.le (Real.sqrt_nonneg D)]
  rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hroot)]
  apply lt_of_mul_lt_mul_left _ hD.le
  apply lt_of_le_of_lt _ h₂
  refine (mul_le_mul_of_nonneg_right hh (sub_nonneg.mpr hroot)).trans_eq ?_
  rw [← eq]
  have hsq := Real.sq_sqrt hD.le
  nlinarith only [congrArg (fun z => u x * z) hsq]

theorem averagedMonotone {k u : ℝ → ℝ} {B a δ : ℝ}
    (hk : Integrable k) (hn : ∀ s, 0 ≤ k s) (hs : ∀ s, δ < |s| → k s = 0)
    (hu : Measurable u) (hb : ∀ y, |u y| ≤ B)
    (inc : MonotoneOn u (Icc (a - 2 * δ) (a + 2 * δ))) :
    MonotoneOn (average k u) (Icc (a - δ) (a + δ)) := by
  have hI (x : ℝ) : Integrable (fun s => k s * u (x + s)) :=
    hk.mul_bdd (g := fun s => u (x + s)) (c := B)
      ((hu.comp (measurable_const.add measurable_id)).aestronglyMeasurable)
      (.of_forall fun s => by simpa only [Real.norm_eq_abs] using hb (x + s))
  intro x hx y hy hxy
  apply integral_mono (hI x) (hI y)
  intro s
  rcases lt_or_ge δ |s| with h | h
  · simp [hs s h]
  obtain ⟨hl, hr⟩ := abs_le.mp h
  exact mul_le_mul_of_nonneg_left
    (inc (show x + s ∈ Icc (a - 2 * δ) (a + 2 * δ) from
      ⟨by linarith [hx.1], by linarith [hx.2]⟩)
      ⟨by linarith [hy.1], by linarith [hy.2]⟩ (add_le_add_left hxy s)) (hn s)

-- claim: S02-proposition-7@1
/-- The two one-sided limits in (4.7) and discontinuity at the isolated zero.
The monotonicity hypothesis explicitly covers the union of the translated
windows, out to 2δ on both sides. This sufficient condition is stronger than
monotonicity on a δ-neighbourhood alone. -/
theorem steadyJump {k u : ℝ → ℝ} {B a δ ε : ℝ} (hd : 0 < δ)
    (hk : Integrable k) (hc : ∀ᵐ s ∂volume, ContinuousAt k s)
    (hn : ∀ s, 0 ≤ k s) (hs : ∀ s, δ < |s| → k s = 0)
    (hu : Measurable u) (hb : ∀ y, |u y| ≤ B) (h0 : u a = 0)
    (inc : MonotoneOn u (Icc (a - 2 * δ) (a + 2 * δ)))
    (left : ∀ x ∈ Ioo (a - δ) a, u x < 0)
    (right : ∀ x ∈ Ioo a (a + δ), 0 < u x)
    (threshold : ε ^ 2 * (∫ s, k s) < 1)
    (steady : ∀ x, u x ^ 3 + (ε ^ 2 * (∫ s, k s) - 1) * u x = ε ^ 2 * average k u x) :
    let D := 1 - ε ^ 2 * (∫ s, k s)
    Tendsto u (𝓝[>] a) (𝓝 (√D)) ∧ Tendsto u (𝓝[<] a) (𝓝 (-√D)) ∧
      ¬ContinuousAt u a := by
  let D := 1 - ε ^ 2 * (∫ s, k s)
  let F := fun x => ε ^ 2 * average k u x
  have hD : 0 < D := sub_pos.mpr threshold
  have eq (x : ℝ) : u x ^ 3 - D * u x = F x := by
    unfold D F
    linarith only [steady x]
  have hF : Continuous F := continuous_const.mul (continuous_average hk hc
    hu.aestronglyMeasurable (B := B)
    (.of_forall fun y => by simpa only [Real.norm_eq_abs] using hb y))
  have hZ : F a = 0 := by rw [← eq, h0]; ring
  have ht := hF.tendsto a
  rw [hZ] at ht
  have hm := averagedMonotone hk hn hs hu hb inc
  have ha : a ∈ Icc (a - δ) (a + δ) := ⟨by linarith, by linarith⟩
  have hR : Tendsto u (𝓝[>] a) (𝓝 (√D)) := by
    apply positiveBranch hD (ht.mono_left nhdsWithin_le_nhds)
    filter_upwards [self_mem_nhdsWithin,
      mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (show a < a + δ by linarith))] with x hx hx'
    have hax : a < x := hx
    have hxa : x < a + δ := hx'
    refine ⟨right x ⟨hax,hxa⟩, ?_, eq x⟩
    rw [← hZ]
    exact mul_le_mul_of_nonneg_left (hm ha ⟨ha.1.trans hax.le, hxa.le⟩ hax.le) (sq_nonneg _)
  have hL : Tendsto (fun x => -u x) (𝓝[<] a) (𝓝 (√D)) := by
    have hl := (ht.mono_left (nhdsWithin_le_nhds (s := Iio a))).neg
    rw [neg_zero] at hl
    apply positiveBranch hD hl
    filter_upwards [self_mem_nhdsWithin,
      mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds (show a - δ < a by linarith))] with x hx hx'
    have hxa : x < a := hx
    have hax : a - δ < x := hx'
    refine ⟨neg_pos.mpr (left x ⟨hax,hxa⟩), neg_nonneg.mpr ?_, ?_⟩
    · rw [← hZ]
      exact mul_le_mul_of_nonneg_left (hm ⟨hax.le, hxa.le.trans ha.2⟩ ha hxa.le) (sq_nonneg _)
    · linarith only [eq x]
  refine ⟨hR, by simpa using hL.neg, ?_⟩
  intro hcont
  have contradiction := tendsto_nhds_unique hR (hcont.tendsto.mono_left nhdsWithin_le_nhds)
  exact (Real.sqrt_pos.2 hD).ne' (contradiction.trans h0)
#print axioms steadyJump

end NonLocalLib.Application.S02
