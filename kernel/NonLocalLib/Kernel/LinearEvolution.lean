module

public import Mathlib.Analysis.SpecialFunctions.Exponential
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.ODE.Gronwall
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Variation of constants for a bounded autonomous operator

The state space is a real Banach space. A continuous load is required
only on the time interval. Derivatives at the endpoints are relative
to the interval. The explicit propagator also gives a uniform bound
when the operator, initial data and loads vary in a bounded family.
-/

@[expose] public section

open Set MeasureTheory
open scoped Topology

noncomputable section

namespace NonLocalLib.Kernel.LinearEvolution

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {T t L B M : ℝ} {A : E →L[ℝ] E} {x : E} {u b : ℝ → E}

def prop (A : E →L[ℝ] E) (t : ℝ) := NormedSpace.exp (t • A)

def response (A : E →L[ℝ] E) (b : ℝ → E) (x : E) (t : ℝ) : E :=
  prop A t (x + ∫ s in (0 : ℝ)..t, prop (-A) s (b s))

def Solves (A : E →L[ℝ] E) (b : ℝ → E) (x : E) (T : ℝ) (u : ℝ → E) : Prop :=
  u 0 = x ∧ ∀ t ∈ Icc 0 T, HasDerivWithinAt u (A (u t) + b t) (Icc 0 T) t

theorem prop_deriv (A : E →L[ℝ] E) (t : ℝ) :
    HasDerivAt (prop A) (A * prop A t) t := hasDerivAt_exp_smul_const' A t

theorem prop_continuous (A : E →L[ℝ] E) : Continuous (prop A) :=
  continuous_iff_continuousAt.mpr fun t => (prop_deriv A t).continuousAt

omit [CompleteSpace E] in
@[simp] theorem prop_zero (A : E →L[ℝ] E) (x : E) : prop A 0 x = x := by
  rw [prop, zero_smul, NormedSpace.exp_zero]
  rfl

theorem prop_sub (A : E →L[ℝ] E) (t s : ℝ) (x : E) :
    prop A t (prop (-A) s x) = prop A (t - s) x := by
  have hc := ((Commute.refl A).smul_left t).smul_right (-s)
  unfold prop
  have h := NormedSpace.exp_add_of_commute_of_mem_ball (𝕂 := ℝ) hc
    ((NormedSpace.expSeries_radius_eq_top ℝ (E →L[ℝ] E)).symm ▸ edist_lt_top _ _)
    ((NormedSpace.expSeries_radius_eq_top ℝ (E →L[ℝ] E)).symm ▸ edist_lt_top _ _)
  rw [sub_eq_add_neg, add_smul, h, neg_smul, smul_neg]
  rfl

omit [CompleteSpace E] in
@[simp] theorem response_initial (A : E →L[ℝ] E) (b : ℝ → E) (x : E) :
    response A b x 0 = x := by simp [response]

theorem response_deriv (A : E →L[ℝ] E) (hb : Continuous b) (x : E) (t : ℝ) :
    HasDerivAt (response A b x) (A (response A b x t) + b t) t := by
  have hc := (prop_continuous (-A)).clm_apply hb
  have hi := intervalIntegral.integral_hasDerivAt_right
    (hc.intervalIntegrable (0 : ℝ) t) (hc.stronglyMeasurableAtFilter volume _) hc.continuousAt
  have h := (prop_deriv A t).clm_apply (hi.const_add x)
  rw [prop_sub, sub_self, prop_zero] at h
  exact h

omit [CompleteSpace E] in
/-- Locality in the load makes a constant extension outside [0,T] harmless. -/
theorem response_congr (A : E →L[ℝ] E) (x : E) {f g : ℝ → E}
    (h : EqOn f g (Icc 0 T)) : EqOn (response A f x) (response A g x) (Icc 0 T) := by
  intro t ht
  unfold response
  congr 2
  apply intervalIntegral.integral_congr
  rw [uIcc_of_le ht.1]
  intro s hs
  exact congrArg (prop (-A) s) (h (Icc_subset_Icc_right ht.2 hs))

theorem response_solves (A : E →L[ℝ] E) (hb : ContinuousOn b (Icc 0 T)) (x : E) :
    Solves A b x T (response A b x) := by
  refine ⟨response_initial _ _ _, ?_⟩
  intro t ht
  let r : ℝ → ℝ := fun s => max 0 (min s T)
  have hr : Continuous r := continuous_const.max (continuous_id.min continuous_const)
  have hT : 0 ≤ T := ht.1.trans ht.2
  have hbr : Continuous (b ∘ r) :=
    hb.comp_continuous hr (fun s => ⟨le_max_left _ _, max_le hT (min_le_right _ _)⟩)
  have he : EqOn b (b ∘ r) (Icc 0 T) := by
    intro s hs
    simp only [Function.comp_apply, r, min_eq_left hs.2, max_eq_right hs.1]
  have he' := response_congr A x he
  rw [he' ht, he ht]
  exact (response_deriv A hbr x t).hasDerivWithinAt.congr (fun _ hs => he' hs) (he' ht)

/-- Multiply by the inverse propagator and differentiate to recover the
variation-of-constants formula. Uniqueness is on the prescribed interval. -/
theorem Solves.eq_response (hu : Solves A b x T u) (hb : ContinuousOn b (Icc 0 T)) :
    EqOn u (response A b x) (Icc 0 T) := by
  intro t ht
  let F := fun s => prop (-A) s (u s)
  let f := fun s => prop (-A) s (b s)
  have hd (s : ℝ) (hs : s ∈ Icc 0 T) : HasDerivWithinAt F (f s) (Icc 0 T) s := by
    have he : HasDerivAt (prop (-A)) (prop (-A) s * (-A)) s :=
      hasDerivAt_exp_smul_const (-A) s
    have h := he.hasDerivWithinAt.clm_apply (hu.2 s hs)
    have hneg : (prop (-A) s * (-A)) (u s) = -prop (-A) s (A (u s)) := by
      change prop (-A) s (-(A (u s))) = _
      rw [map_neg]
    rw [hneg, map_add, neg_add_cancel_left] at h
    exact h
  have hsub : Icc 0 t ⊆ Icc 0 T := Icc_subset_Icc_right ht.2
  have hc : ContinuousOn F (Icc 0 T) := fun s hs => (hd s hs).continuousWithinAt
  have hf : ContinuousOn f (Icc 0 T) := (prop_continuous (-A)).continuousOn.clm_apply hb
  have hi : (∫ s in (0 : ℝ)..t, f s) = F t - F 0 := by
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht.1 (hc.mono hsub) ?_ ?_
    · intro s hs
      exact (hd s (hsub (Ioo_subset_Icc_self hs))).hasDerivAt
        (Icc_mem_nhds hs.1 (hs.2.trans_le ht.2))
    · apply ContinuousOn.intervalIntegrable
      rw [uIcc_of_le ht.1]
      exact hf.mono hsub
  have hz : F 0 = x := by simp [F, hu.1]
  change u t = prop A t (x + ∫ s in (0 : ℝ)..t, f s)
  rw [hi, hz, add_comm, sub_add_cancel]
  unfold F
  rw [prop_sub, sub_self, prop_zero]

/-- Duhamel representation in forward time. -/
theorem duhamel (A : E →L[ℝ] E) (hb : ContinuousOn b (Icc 0 T)) (x : E)
    (ht : t ∈ Icc 0 T) :
    response A b x t = prop A t x + ∫ s in (0 : ℝ)..t, prop A (t-s) (b s) := by
  have hc := (prop_continuous (-A)).continuousOn.clm_apply hb
  have hi : IntervalIntegrable (fun s => prop (-A) s (b s)) volume 0 t := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le ht.1]
    exact hc.mono (Icc_subset_Icc_right ht.2)
  rw [response, map_add, ← (prop A t).intervalIntegral_comp_comm hi]
  simp only [prop_sub]

theorem prop_bound (hA : ‖A‖ ≤ L) (ht : 0 ≤ t) (x : E) :
    ‖prop A t x‖ ≤ Real.exp (L * t) * ‖x‖ := by
  let f := fun s => prop A s x
  have hd (s : ℝ) : HasDerivAt f (A (f s)) s := by
    have h := (prop_deriv A s).clm_apply (hasDerivAt_const s x)
    rw [map_zero, add_zero] at h
    exact h
  have hc : Continuous f := continuous_iff_continuousAt.mpr fun s => (hd s).continuousAt
  have hz : ‖f 0‖ ≤ ‖x‖ := by simp [f]
  have hr (s : ℝ) (_ : s ∈ Ico 0 t) : ‖A (f s)‖ ≤ L * ‖f s‖ + 0 :=
    (A.le_of_opNorm_le hA _).trans_eq (add_zero _).symm
  have h := norm_le_gronwallBound_of_norm_deriv_right_le hc.continuousOn
    (f' := fun s => A (f s)) (fun s _ => (hd s).hasDerivWithinAt) hz hr t ⟨ht, le_rfl⟩
  rw [gronwallBound_ε0, sub_zero, mul_comm ‖x‖] at h
  exact h

/-- Uniform bound from bounds on initial value, operator and load. -/
theorem response_bound (hA : ‖A‖ ≤ L) (hb : ContinuousOn b (Icc 0 T))
    (hx : ‖x‖ ≤ M) (hf : ∀ s ∈ Icc 0 T, ‖b s‖ ≤ B) (ht : t ∈ Icc 0 T) :
    ‖response A b x t‖ ≤ Real.exp (L * T) * (M + T * B) := by
  have hL := (norm_nonneg _).trans hA
  have hB := (norm_nonneg _).trans (hf t ht)
  have he (s : ℝ) (hs : s ∈ Icc 0 T) (z : E) :
      ‖prop A s z‖ ≤ Real.exp (L * T) * ‖z‖ :=
    (prop_bound hA hs.1 z).trans (mul_le_mul_of_nonneg_right
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hs.2 hL)) (norm_nonneg _))
  have hi : ‖∫ s in (0 : ℝ)..t, prop A (t-s) (b s)‖ ≤ Real.exp (L * T) * B * |t - 0| := by
    apply intervalIntegral.norm_integral_le_of_norm_le_const
    rw [uIoc_of_le ht.1]
    intro s hs
    have hst : t - s ∈ Icc 0 T := ⟨sub_nonneg.mpr hs.2, by linarith [hs.1, ht.2]⟩
    exact (he _ hst _).trans (mul_le_mul_of_nonneg_left
      (hf s ⟨hs.1.le, hs.2.trans ht.2⟩) (Real.exp_pos _).le)
  rw [duhamel A hb x ht]
  rw [sub_zero, abs_of_nonneg ht.1] at hi
  have h₁ := (he _ ht x).trans (mul_le_mul_of_nonneg_left hx (Real.exp_pos _).le)
  have h₂ := hi.trans (mul_le_mul_of_nonneg_left ht.2 (by positivity))
  exact (norm_add_le _ _).trans ((add_le_add h₁ h₂).trans_eq (by ring))

end NonLocalLib.Kernel.LinearEvolution
