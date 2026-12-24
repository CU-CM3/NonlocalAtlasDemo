module

public import NonLocalLib.Kernel.RandomTime
public import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# A killed process observed at an independent inverse clock

H4, Meerschaert, Nane and Vellaisamy, *Ann. Probab.* 37 (2009),
Theorem 3.1, p. 987 (PDF p. 9), DOI 10.1214/08-AOP426.
https://doi.org/10.1214/08-AOP426
The journal page was read at the indexed URL, without a second
byte-level check of the indexed digest.
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.H4

open MeasureTheory Filter Topology NonLocalLib.Kernel.InverseClock NonLocalLib.Kernel.RandomTime

variable {Ω W E : Type*} [MeasurableSpace Ω] [MeasurableSpace W] [MeasurableSpace E]
  {P : Measure Ω} {Q : Measure W} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
  {U : W → ℝ → ℝ} {X : Ω × ℝ → E} {τ : Ω → ℝ} {f : E → ℝ} {C : ℝ}

def killed (X : Ω × ℝ → E) (τ : Ω → ℝ) (f : E → ℝ) (p : Ω × ℝ) : ℝ :=
  if p.2 < τ p.1 then f (X p) else 0

def heat (P : Measure Ω) (X : Ω × ℝ → E) (τ : Ω → ℝ) (f : E → ℝ) (s : ℝ) : ℝ :=
  ∫ ω, killed X τ f (ω,s) ∂P

theorem killed_measurable (hx : Measurable X) (ht : Measurable τ) (hf : Measurable f) :
    Measurable (killed X τ f) :=
  Measurable.ite (measurableSet_lt measurable_snd (ht.comp measurable_fst))
    (hf.comp hx) measurable_const

omit [MeasurableSpace Ω] [MeasurableSpace E] in
theorem killed_bound (hb : ∀ x, |f x| ≤ C) (p : Ω × ℝ) : |killed X τ f p| ≤ C := by
  unfold killed
  split
  · exact hb _
  · rw [abs_zero]
    exact (abs_nonneg _).trans (hb (X p))

theorem heat_measurable (P : Measure Ω) [IsProbabilityMeasure P]
    (hx : Measurable X) (ht : Measurable τ) (hf : Measurable f) :
    Measurable (heat P X τ f) :=
  (killed_measurable hx ht hf).stronglyMeasurable.integral_prod_left'.measurable

omit [MeasurableSpace E] in
theorem heat_bound (P : Measure Ω) [IsProbabilityMeasure P]
    (hb : ∀ x, |f x| ≤ C) (s : ℝ) : |heat P X τ f s| ≤ C := by
  have h := norm_integral_le_of_norm_le_const (μ := P)
    (f := fun ω => killed X τ f (ω,s)) (C := C)
    (Eventually.of_forall fun ω => by simpa only [Real.norm_eq_abs] using
      (killed_bound (X := X) (τ := τ) hb (ω,s)))
  simpa [heat] using h

/-- A positive lifetime and right continuity of the observed payoff
almost surely at time zero give the killed semigroup trace. -/
theorem heat_trace (hx : Measurable X) (ht : Measurable τ) (hf : Measurable f)
    (hb : ∀ x, |f x| ≤ C) (x : E)
    (hstart : ∀ᵐ ω ∂P, 0 < τ ω ∧ X (ω,0) = x ∧
      ContinuousWithinAt (fun s => f (X (ω,s))) (Set.Ici 0) 0) :
    heat P X τ f 0 = f x ∧ ContinuousWithinAt (heat P X τ f) (Set.Ici 0) 0 := by
  have he : heat P X τ f 0 = f x := by
    calc
      _ = ∫ _ω, f x ∂P := integral_congr_ae (by
        filter_upwards [hstart] with ω hω
        simp [killed, hω.1, hω.2.1])
      _ = _ := by simp
  refine ⟨he, ?_⟩
  have hlim : ∀ᵐ ω ∂P, Tendsto (fun s => killed X τ f (ω,s)) (𝓝[≥] 0) (𝓝 (f x)) := by
    filter_upwards [hstart] with ω hω
    have h : Tendsto (fun s => f (X (ω,s))) (𝓝[≥] 0) (𝓝 (f x)) := by
      simpa only [hω.2.1] using hω.2.2.tendsto
    refine h.congr' ?_
    filter_upwards [mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hω.1)] with s hs
    exact (ite_eq_left (show s < τ ω from hs)).symm
  have hh := tendsto_integral_filter_of_dominated_convergence (μ := P)
    (F := fun s ω => killed X τ f (ω,s)) (f := fun _ => f x)
    (fun _ => C)
    (Eventually.of_forall fun s =>
      ((killed_measurable hx ht hf).comp (measurable_id.prodMk
        (measurable_const (a := s)))).aestronglyMeasurable)
    (Eventually.of_forall fun s => Eventually.of_forall fun ω => by
      simpa only [Real.norm_eq_abs] using (killed_bound (X := X) (τ := τ) hb (ω,s)))
    (integrable_const _) hlim
  rw [ContinuousWithinAt, he]
  unfold heat
  simpa using hh

/-- Move an absolutely convergent heat expansion at a single spatial
point through the clock expectation. The multiplier is the Laplace
transform of the inverse clock. -/
theorem spectral_mixture (Q : Measure W) [IsProbabilityMeasure Q]
    (hp : ∀ w, Path (U w)) (hu : ∀ s ≥ 0, Measurable (fun w => U w s))
    {g : ℝ → ℝ} {a eigen : ℕ → ℝ} (ha : Summable (fun n => |a n|))
    (hl : ∀ n, 0 ≤ eigen n) (hg : ∀ s ≥ 0, g s = ∑' n, a n * Real.exp (-eigen n * s))
    (t : ℝ) :
    (∫ w, g (inverse (U w) t) ∂Q) =
      ∑' n, a n * ∫ w, Real.exp (-eigen n * inverse (U w) t) ∂Q := by
  let F := fun n w => a n * Real.exp (-eigen n * inverse (U w) t)
  have hb (n : ℕ) (w : W) : ‖F n w‖ ≤ |a n| := by
    unfold F
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
    exact mul_le_of_le_one_right (abs_nonneg _)
      (Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg
        (neg_nonpos.mpr (hl n)) ((hp w).inverse_nonneg _)))
  have hi (n : ℕ) : Integrable (F n) Q :=
    (integrable_const |a n|).mono'
      (measurable_const.mul (measurable_const.mul (inverse_measurable hp hu t)).exp).aestronglyMeasurable
      (Eventually.of_forall (hb n))
  have hs : Summable fun n => ∫ w, ‖F n w‖ ∂Q := by
    refine Summable.of_nonneg_of_le (fun n => integral_nonneg fun w => norm_nonneg _) ?_ ha
    intro n
    simpa using integral_mono (hi n).norm (integrable_const |a n|) (hb n)
  calc
    _ = ∫ w, ∑' n, F n w ∂Q :=
      integral_congr_ae (Eventually.of_forall fun w => hg _ ((hp w).inverse_nonneg _))
    _ = ∑' n, ∫ w, F n w ∂Q := (integral_tsum_of_summable_integral_norm hi hs).symm
    _ = _ := tsum_congr fun n => integral_const_mul _ _

-- claim: H4-t3-1@1
/-- Independent model of the killed expectation, its semigroup mixture
and the initial trace in Theorem 3.1. Assume a bounded measurable payoff,
a jointly measurable process starting at x with positive measurable
lifetime and right-continuous payoff there almost surely, and a separate
strictly increasing unbounded right-continuous clock starting at zero.
The Brownian generator, stable density, classical PDE and uniqueness
remain open. The indexed journal page was read without a new file hash. -/
theorem killed_mixture_and_trace (Q : Measure W) [IsProbabilityMeasure Q]
    (hp : ∀ w, Path (U w)) (hu : ∀ s ≥ 0, Measurable (fun w => U w s))
    (hx : Measurable X) (ht : Measurable τ) (hf : Measurable f) (hb : ∀ x, |f x| ≤ C)
    (x : E) (hstart : ∀ᵐ ω ∂P, 0 < τ ω ∧ X (ω,0) = x ∧
      ContinuousWithinAt (fun s => f (X (ω,s))) (Set.Ici 0) 0) :
    (∀ t, (∫ p : Ω × W, killed X τ f (p.1,inverse (U p.2) t) ∂P.prod Q) =
      ∫ s, heat P X τ f s ∂Q.map (fun w => inverse (U w) t)) ∧
    Tendsto (fun t => ∫ p : Ω × W, killed X τ f (p.1,inverse (U p.2) t) ∂P.prod Q)
      (𝓝 0) (𝓝 (f x)) := by
  have hm := heat_measurable P hx ht hf
  have he (t) := mix_integral P Q (killed_measurable hx ht hf)
    (inverse_measurable hp hu t) (killed_bound hb)
  refine ⟨he, ?_⟩
  obtain ⟨hzero, hc⟩ := heat_trace hx ht hf hb x hstart
  rw [← hzero]
  refine (initial_value Q hp hu hm (fun s _ => heat_bound P hb s) hc).congr ?_
  intro t
  exact ((he t).trans (integral_map (inverse_measurable hp hu t).aemeasurable
    hm.aestronglyMeasurable)).symm

#print axioms spectral_mixture
#print axioms killed_mixture_and_trace

end NonLocalLib.Application.H4
