module

public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# N10 · Fractional energy of a single spatial jump

D'Elia et al., arXiv:2002.01401v2, §5 and §5.2, pp. 32–35.
https://arxiv.org/pdf/2002.01401v2

We test one face in one dimension. The product variables are the positive
jump length h and the starting point x. The squared difference is supported
on x ∈ (−h,0], so for 0 < h < δ only the two neighboring intervals of length
δ enter. We count one orientation. A symmetric two-orientation convention
would double the value. Integrability is tested before computing an integral.
-/

@[expose] public section

noncomputable section
namespace NonLocalLib.Application.N10

open MeasureTheory Set

def step (x : ℝ) : ℝ := if 0 < x then 1 else 0

def face (k : ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  k p.1 * (step (p.2 + p.1) - step p.2) ^ 2

def jumps (ε δ : ℝ) : Measure (ℝ × ℝ) :=
  (volume.restrict (Ioo ε δ)).prod volume

def fractional (s h : ℝ) : ℝ := h ^ (-1 - 2 * s)

lemma step_measurable : Measurable step :=
  Measurable.ite measurableSet_Ioi measurable_const measurable_const

lemma face_measurable {k : ℝ → ℝ} (hk : Measurable k) : Measurable (face k) :=
  (hk.comp measurable_fst).mul (((step_measurable.comp (measurable_snd.add measurable_fst)).sub
    (step_measurable.comp measurable_snd)).pow_const 2)

/-- For fixed h > 0 the crossing region is an interval of length h. -/
lemma crossing (k : ℝ → ℝ) {h : ℝ} (hh : 0 < h) :
    (fun x => face k (h,x)) = (Ioc (-h) 0).indicator (fun _ => k h) := by
  funext x
  by_cases hx : 0 < x
  · have hxh := add_pos hx hh
    simp [face, step, hx, hxh, Set.indicator, not_le.mpr hx]
  have hx0 := le_of_not_gt hx
  by_cases hp : -h < x
  · have hxh : 0 < x + h := by linarith
    simp [face, step, Set.indicator, hx, hxh, hp, hx0]
  · have hxh : ¬0 < x + h := by linarith
    simp [face, step, Set.indicator, hx, hxh, hp]

lemma crossingIntegral (k : ℝ → ℝ) {h : ℝ} (hh : 0 < h) :
    (∫ x, face k (h,x)) = h * k h := by
  rw [crossing k hh, integral_indicator measurableSet_Ioc, setIntegral_const,
    Real.volume_real_Ioc, zero_sub, neg_neg, max_eq_left hh.le, smul_eq_mul]

variable {k : ℝ → ℝ} {ε δ s : ℝ}

/-- The full product-space criterion uses exactly the first absolute
moment of the kernel, including for kernels of infinite mass. -/
theorem face_iff (hk : Measurable k) (hε : 0 ≤ ε) :
    Integrable (face k) (jumps ε δ) ↔
      IntegrableOn (fun h => h * |k h|) (Ioo ε δ) := by
  rw [jumps, integrable_prod_iff (face_measurable hk).aestronglyMeasurable]
  have hi : ∀ᵐ h ∂volume.restrict (Ioo ε δ), Integrable (fun x => face k (h, x)) volume := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with h hh
    rw [crossing k (hε.trans_lt hh.1), integrable_indicator_iff measurableSet_Ioc]
    exact integrableOn_const
  rw [and_iff_right hi]
  apply integrable_congr
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with h hh
  have heq : (fun x => ‖face k (h, x)‖) = fun x => face (fun y => |k y|) (h, x) := by
    funext x
    simp only [face, Real.norm_eq_abs, abs_mul, abs_pow, sq_abs]
  exact (congrArg (fun f : ℝ → ℝ => ∫ x, f x) heq).trans
    (crossingIntegral _ (hε.trans_lt hh.1))

theorem integrableKernel (hk : Measurable k) (hi : IntegrableOn k (Ioo 0 δ)) :
    Integrable (face k) (jumps 0 δ) := by
  rw [face_iff hk le_rfl]
  refine (hi.abs.const_mul δ).mono' (measurable_id.mul hk.norm).aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with h hh
  change ‖h * |k h|‖ ≤ δ * |k h|
  rw [Real.norm_eq_abs, abs_mul, abs_abs, abs_of_pos hh.1]
  exact mul_le_mul_of_nonneg_right hh.2.le (abs_nonneg _)

lemma reducePower (s : ℝ) {h : ℝ} (hh : 0 < h) : h * fractional s h = h ^ (-2 * s) := by
  rw [fractional, mul_comm, ← Real.rpow_add_one hh.ne']
  congr 1
  ring

lemma power_iff (s : ℝ) (hε : 0 ≤ ε) :
    Integrable (face (fractional s)) (jumps ε δ) ↔
      IntegrableOn (fun h : ℝ => h ^ (-2 * s)) (Ioo ε δ) := by
  rw [face_iff (k := fractional s) (measurable_id.pow_const (-1 - 2 * s)) hε]
  apply integrableOn_congr_fun _ measurableSet_Ioo
  intro h hh
  have hp := hε.trans_lt hh.1
  change h * |fractional s h| = _
  rw [abs_of_pos (show 0 < fractional s h from Real.rpow_pos_of_pos hp _)]
  exact reducePower s hp

/-- A strictly positive lower cutoff removes this face singularity for
every real order. -/
theorem positiveCutoff (s δ : ℝ) (hε : 0 < ε) :
    Integrable (face (fractional s)) (jumps ε δ) := by
  rw [power_iff s hε.le]
  have hc : ContinuousOn (fun h : ℝ => h ^ (-2 * s)) (Icc ε δ) :=
    continuousOn_id.rpow_const fun h hh => Or.inl (hε.trans_le hh.1).ne'
  exact (hc.integrableOn_compact isCompact_Icc).mono_set Ioo_subset_Icc_self

-- claim: N10-result-2@2
/-- A single one-dimensional unit jump has finite face energy for every
measurable integrable kernel on (0,δ). For the fractional kernel h^(-1-2s)
we prove the sharp threshold s < 1/2, including divergence at the endpoint,
and compute the exact one-orientation energy in the finite case. A positive
cutoff restores finiteness. This is a local face calculation, without a
higher-dimensional mesh, global trial-space claim or DG convergence proof. -/
theorem jumpThreshold (hδ : 0 < δ) (s : ℝ) :
    (∀ k : ℝ → ℝ, Measurable k → IntegrableOn k (Ioo 0 δ) →
      Integrable (face k) (jumps 0 δ)) ∧
    (Integrable (face (fractional s)) (jumps 0 δ) ↔ s < 1/2) ∧
    (s < 1/2 → (∫ p, face (fractional s) p ∂jumps 0 δ) = δ ^ (1 - 2 * s) / (1 - 2 * s)) ∧
    (∀ ε > 0, Integrable (face (fractional s)) (jumps ε δ)) := by
  have hiff : Integrable (face (fractional s)) (jumps 0 δ) ↔ s < 1/2 := by
    rw [power_iff s le_rfl, intervalIntegral.integrableOn_Ioo_rpow_iff hδ]
    constructor <;> intro h <;> linarith
  refine ⟨fun _ => integrableKernel, hiff, ?_, fun _ h => positiveCutoff s δ h⟩
  intro hs
  have hi := hiff.mpr hs
  rw [jumps] at hi ⊢
  rw [integral_prod _ hi]
  calc
    _ = ∫ h in Ioo 0 δ, h ^ (-2 * s) := by
      apply setIntegral_congr_fun measurableSet_Ioo
      intro h hh
      exact (crossingIntegral _ hh.1).trans (reducePower _ hh.1)
    _ = ∫ h in Ioc 0 δ, h ^ (-2 * s) := setIntegral_congr_set Ioo_ae_eq_Ioc
    _ = _ := by
      rw [← intervalIntegral.integral_of_le hδ.le,
        integral_rpow (Or.inl (by linarith : -1 < -2 * s)),
        show -2 * s + 1 = 1 - 2 * s by ring, Real.zero_rpow (by linarith : 1 - 2 * s ≠ 0),
        sub_zero]

#print axioms jumpThreshold

end NonLocalLib.Application.N10
