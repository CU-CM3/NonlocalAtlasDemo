module

public import NonLocalLib.Application.C10
public import NonLocalLib.Application.C10Average
public import NonLocalLib.Application.C10MeasuresOpen
public import NonLocalLib.Application.C10RoundTwoCuts
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

open MeasureTheory Filter Topology Set NonLocalLib.Kernel.Translation NonLocalLib.Kernel.Fractional NonLocalLib.Application.C10.Average
open scoped RealInnerProductSpace ContDiff NNReal

noncomputable section

namespace NonLocalLib.Application.C10

namespace Derivative

variable {n : ℕ} {s : ℝ} {f : Space n → ℝ}

/-- Averaging translated vector tests gives the sharp variation
bound. No differentiability of the original datum is required. -/
theorem averagedBound [NeZero n] (hs : 0 < s) (hs' : s < 1)
    (hf : Integrable f) (hb : BddAbove (tests s f))
    (ν : Measure (Space n)) [IsProbabilityMeasure ν] :
    BddAbove (tests s (mean (movePoint n) ν f)) ∧
    sSup (tests s (mean (movePoint n) ν f)) ≤ sSup (tests s f) := by
  have bound : ∀ b ∈ tests s (mean (movePoint n) ν f), b ≤ sSup (tests s f) := by
    rintro b ⟨φ,hd,hc,hφ,rfl⟩
    obtain ⟨B,hB,_⟩ := testControl hs hs' hd hc hφ
    have hm : StronglyMeasurable (div s φ) := by
      have hk := measurable_kernel (E:=Space n) (normalization n s) s
      have hm := hd.continuous.stronglyMeasurable
      have ht : StronglyMeasurable (Function.uncurry (trace (kernel (normalization n s) s) φ)) :=
        ((hm.comp_measurable (measurable_fst.add measurable_snd)).sub
          (hm.comp_measurable measurable_fst)).inner (hk.comp_measurable measurable_snd)
      exact ht.integral_prod_right'
    have hi : Integrable (Function.uncurry (fun x z => f (x-z) * div s φ x))
        (volume.prod ν) := by
      have hr : Integrable (fun p : Space n × Space n => f (p.1-p.2)) (volume.prod ν) :=
        (motionPreserving (movePoint n) ν).integrable_comp_of_integrable hf
      exact hr.mul_bdd (c:=B) hm.aestronglyMeasurable.comp_fst
        (ae_of_all _ fun p => hB p.1)
    change (∫ x, (∫ z, f (x-z) ∂ν) * div s φ x) ≤ _
    simp_rw [← integral_mul_const]
    rw [integral_integral_swap hi]
    apply le_trans _ (show (∫ _z, sSup (tests s f) ∂ν) ≤ sSup (tests s f) by simp)
    apply integral_mono hi.integral_prod_right (integrable_const _)
    intro z
    apply le_csSup hb
    refine ⟨fun y => φ (y+z),hd.comp (contDiff_id.add contDiff_const),
      hc.comp_homeomorph (Homeomorph.addRight z),fun y => hφ _,?_⟩
    simp only [Function.uncurry]
    rw [← integral_add_right_eq_self (fun x => f (x-z) * div s φ x) z]
    simp only [add_sub_cancel_right]
    apply integral_congr_ae
    filter_upwards with y
    simp [div,divergence,trace,add_right_comm y z]
  exact ⟨⟨_,bound⟩,csSup_le (tests_nonempty _ _) bound⟩

#print axioms averagedBound

theorem strictAverage [NeZero n] (hs : 0 < s) (hs' : s < 1)
    (hf : Integrable f) (hb : BddAbove (tests s f)) :
    ∃ u : ℕ → Space n → ℝ,
      (∀ k, ContDiff ℝ ∞ (u k) ∧ Integrable (u k) ∧ BddAbove (tests s (u k))) ∧
      Tendsto (fun k => ∫ x, ‖u k x - f x‖) atTop (𝓝 0) ∧
      Tendsto (fun k => sSup (tests s (u k))) atTop (𝓝 (sSup (tests s f))) := by
  let u := fun k => mean (movePoint n) (law n k) f
  have h₁ := l1Converges (movePoint n) hf
  have hu (k) : Integrable (u k) := memLp_one_iff_integrable.mp
    (meanMemLp (movePoint n) (law n k) le_rfl ENNReal.one_ne_top
      (memLp_one_iff_integrable.mpr hf))
  have hu' (k) := averagedBound hs hs' hf hb (law n k)
  exact ⟨u,fun k => ⟨smooth hf.locallyIntegrable k,hu k,(hu' k).1⟩,h₁,
    strictConvergence hs hs' hf hu h₁ (fun k => (hu' k).1) (fun k => (hu' k).2)⟩

#print axioms strictAverage

theorem strictCompact [NeZero n] (hs : 0 < s) (hs' : s < 1)
    (hf : Integrable f) (hb : BddAbove (tests s f)) :
    ∃ u : ℕ → Space n → ℝ,
      (∀ k, ContDiff ℝ ∞ (u k) ∧ HasCompactSupport (u k) ∧
        Integrable (u k) ∧ BddAbove (tests s (u k))) ∧
      Tendsto (fun k => ∫ x, ‖u k x - f x‖) atTop (𝓝 0) ∧
      Tendsto (fun k => sSup (tests s (u k))) atTop (𝓝 (sSup (tests s f))) := by
  obtain ⟨u,hu,h₁,h₂⟩ := strictAverage hs hs' hf hb
  obtain ⟨a⟩ := Cutoffs.existsCutoffs n
  let v := fun k i x => u k x * a.η i x
  have hv (k) := a.cutoffStrict hs hs' (hu k).2.1
    (hu k).1.continuous.measurable (hu k).2.2
  have hs₁ (k) : ∃ i, (∫ x, ‖v k i x - u k x‖) ≤ radius k ∧
      dist (sSup (tests s (v k i))) (sSup (tests s (u k))) ≤ radius k := by
    have hr : 0 < radius k := by unfold radius; positivity
    have h := (hv k).1.eventually (gt_mem_nhds hr)
    obtain ⟨i,hi,hi'⟩ := (h.and (Metric.tendsto_nhds.mp (hv k).2.2 _ hr)).exists
    exact ⟨i,hi.le,hi'.le⟩
  choose r hr hr' using hs₁
  have hi (k) : Integrable (v k (r k)) := a.integralTimes (hu k).2.1 (r k)
  refine ⟨fun k => v k (r k),?_,twice hf (fun k => (hu k).2.1) hi h₁ hr,?_⟩
  · intro k
    exact ⟨(hu k).1.mul (a.smooth _),(a.compact _).mul_left,hi k,(hv k).2.1 (r k)⟩
  rw [tendsto_iff_dist_tendsto_zero] at h₂ ⊢
  have ht := tendsto_one_div_add_atTop_nhds_zero_nat.add h₂
  rw [zero_add] at ht
  refine squeeze_zero (fun _ => dist_nonneg) (fun k => ?_) ht
  exact (dist_triangle _ (sSup (tests s (u k))) _).trans (add_le_add (hr' k) le_rfl)

#print axioms strictCompact

theorem globalMass {D : VectorMeasure (Space n) (Space n)} (hD : Polar s f D) :
    sSup (tests s f) = D.variation.real univ := by
  have h := (openMass hD isOpen_univ).2
  simpa only [localTests,tests,subset_univ,true_and] using h

theorem variationLimit [NeZero n] (hs : 0 < s) (hs' : s < 1)
    (hf : Integrable f) (hb : BddAbove (tests s f))
    {u : ℕ → Space n → ℝ}
    (hu : ∀ k, Integrable (u k) ∧ BddAbove (tests s (u k)))
    (hl : Tendsto (fun k => sSup (tests s (u k))) atTop (𝓝 (sSup (tests s f)))) :
    ∃ D, ∃ V : ℕ → VectorMeasure (Space n) (Space n), Polar s f D ∧ (∀ k, Polar s (u k) (V k)) ∧
      Tendsto (fun k => (V k).variation.real univ) atTop (𝓝 (D.variation.real univ)) := by
  obtain ⟨D,hD,_⟩ := uniqueDerivative hs hs' hf hb
  choose V hV using fun k => (uniqueDerivative hs hs' (hu k).1 (hu k).2).exists
  refine ⟨D,V,hD,hV,?_⟩
  rw [← globalMass hD]
  exact hl.congr' (Eventually.of_forall fun k => globalMass (hV k))

-- claim: C10-t3-7@1
/-- Theorem 3.7. For any fractional BV datum construct smooth
fractional BV approximants converging in L¹, with convergence of
the masses of their vector derivative measures. Translation of the
test and positivity of the mollifier give the upper bound, while
convergence against each fixed test gives the lower bound. -/
theorem smoothBV [NeZero n] (hs : 0 < s) (hs' : s < 1)
    (hf : Integrable f) (hb : BddAbove (tests s f)) :
    ∃ u : ℕ → Space n → ℝ,
      (∀ k, ContDiff ℝ ∞ (u k) ∧ Integrable (u k) ∧ BddAbove (tests s (u k))) ∧
      Tendsto (fun k => ∫ x, ‖u k x - f x‖) atTop (𝓝 0) ∧
      ∃ D, ∃ V : ℕ → VectorMeasure (Space n) (Space n), Polar s f D ∧ (∀ k, Polar s (u k) (V k)) ∧
        Tendsto (fun k => (V k).variation.real univ) atTop (𝓝 (D.variation.real univ)) := by
  obtain ⟨u,hu,h₁,h₂⟩ := strictAverage hs hs' hf hb
  exact ⟨u,hu,h₁,variationLimit hs hs' hf hb (fun k => (hu k).2) h₂⟩

#print axioms smoothBV

-- claim: C10-t3-8@1
/-- Theorem 3.8, p. 17. Obtain smooth compactly supported fractional
BV approximants by selecting a separate cutoff radius for each
mollification. Both the L¹ error and the variation error tend to
zero. Variation here is the mass of the actual derivative measure. -/
theorem compactBV [NeZero n] (hs : 0 < s) (hs' : s < 1)
    (hf : Integrable f) (hb : BddAbove (tests s f)) :
    ∃ u : ℕ → Space n → ℝ,
      (∀ k, ContDiff ℝ ∞ (u k) ∧ HasCompactSupport (u k) ∧
        Integrable (u k) ∧ BddAbove (tests s (u k))) ∧
      Tendsto (fun k => ∫ x, ‖u k x - f x‖) atTop (𝓝 0) ∧
      ∃ D, ∃ V : ℕ → VectorMeasure (Space n) (Space n), Polar s f D ∧ (∀ k, Polar s (u k) (V k)) ∧
        Tendsto (fun k => (V k).variation.real univ) atTop (𝓝 (D.variation.real univ)) := by
  obtain ⟨u,hu,h₁,h₂⟩ := strictCompact hs hs' hf hb
  exact ⟨u,hu,h₁,variationLimit hs hs' hf hb (fun k => (hu k).2.2) h₂⟩

#print axioms compactBV

end Derivative

end NonLocalLib.Application.C10
