module

public import NonLocalLib.Kernel.SecondOrder
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Second-order evolution for integrable loads

For u'' = A u + b the primitive B of the load is continuous even
when b is only integrable in time. Replace velocity v by w = v − B.
The corrected pair solves a classical block problem with forcing
(B,0), so the variation-of-constants results still apply.
-/

@[expose] public section

open Set MeasureTheory

noncomputable section

namespace NonLocalLib.Kernel.SecondOrder

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {T t L : ℝ} {A : E →L[ℝ] E} {x y : E} {u v w b : ℝ → E}

def primitive (b : ℝ → E) (t : ℝ) := ∫ s in (0 : ℝ)..t, b s

def loadSize (b : ℝ → E) (T : ℝ) := ∫ s in (0 : ℝ)..T, ‖b s‖

@[simp] theorem primitive_zero (b : ℝ → E) : primitive b 0 = 0 := by simp [primitive]

theorem primitive_continuous (hT : 0 ≤ T) (hb : IntervalIntegrable b volume 0 T) :
    ContinuousOn (primitive b) (Icc 0 T) := by
  rw [← uIcc_of_le hT]
  exact intervalIntegral.continuousOn_primitive_interval' hb left_mem_uIcc

theorem primitive_bound (hb : IntervalIntegrable b volume 0 T) (ht : t ∈ Icc 0 T) :
    ‖primitive b t‖ ≤ loadSize b T := by
  refine (intervalIntegral.norm_integral_le_integral_norm ht.1).trans ?_
  exact intervalIntegral.integral_mono_interval le_rfl ht.1 ht.2
    (ae_of_all _ (fun s => norm_nonneg (b s))) hb.norm

/-- Integrated acceleration equation. The velocity is continuous as part
of the conclusion below. It need not have a pointwise derivative. -/
structure Mild (A : E →L[ℝ] E) (b : ℝ → E) (x y : E) (T : ℝ)
    (u v : ℝ → E) : Prop where
  position : u 0 = x
  first : ∀ t ∈ Icc 0 T, HasDerivWithinAt u (v t) (Icc 0 T) t
  momentum : ∀ t ∈ Icc 0 T, v t = y + ∫ s in (0 : ℝ)..t, A (u s) + b s

theorem Mild.continuous_position (h : Mild A b x y T u v) :
    ContinuousOn u (Icc 0 T) := fun t ht => (h.first t ht).continuousWithinAt

theorem integral_split (hu : ContinuousOn u (Icc 0 T))
    (hb : IntervalIntegrable b volume 0 T) (ht : t ∈ Icc 0 T) (A : E →L[ℝ] E) :
    (∫ s in (0 : ℝ)..t, A (u s) + b s) =
      primitive (fun s => A (u s)) t + primitive b t := by
  have hst : uIcc 0 t ⊆ uIcc 0 T := by
    rw [uIcc_of_le ht.1, uIcc_of_le (ht.1.trans ht.2)]
    exact Icc_subset_Icc_right ht.2
  refine intervalIntegral.integral_add ?_ (hb.mono_set hst)
  apply ContinuousOn.intervalIntegrable
  rw [uIcc_of_le ht.1]
  exact (A.continuous.comp_continuousOn hu).mono (Icc_subset_Icc_right ht.2)

variable [CompleteSpace E]

/-- Relative derivative of the integral for a load continuous on the
closed interval. A constant extension supplies the endpoint derivatives. -/
theorem primitive_deriv (hb : ContinuousOn b (Icc 0 T)) (ht : t ∈ Icc 0 T) :
    HasDerivWithinAt (primitive b) (b t) (Icc 0 T) t := by
  let r : ℝ → ℝ := fun s => max 0 (min s T)
  have hr : Continuous r := continuous_const.max (continuous_id.min continuous_const)
  have hT : 0 ≤ T := ht.1.trans ht.2
  have hbr : Continuous (b ∘ r) :=
    hb.comp_continuous hr (fun s => ⟨le_max_left _ _, max_le hT (min_le_right _ _)⟩)
  have he : EqOn b (b ∘ r) (Icc 0 T) := by
    intro s hs
    simp only [Function.comp_apply, r, min_eq_left hs.2, max_eq_right hs.1]
  have he' : EqOn (primitive b) (primitive (b ∘ r)) (Icc 0 T) := by
    intro z hz
    apply intervalIntegral.integral_congr
    rw [uIcc_of_le hz.1]
    exact he.mono (Icc_subset_Icc_right hz.2)
  have hi := intervalIntegral.integral_hasDerivAt_right
    (hbr.intervalIntegrable (0 : ℝ) t) (hbr.stronglyMeasurableAtFilter volume _) hbr.continuousAt
  rw [he ht]
  exact hi.hasDerivWithinAt.congr (fun _ hs => he' hs) (he' ht)

/-- Subtract the load primitive from the velocity. -/
theorem Mild.corrected (h : Mild A b x y T u v)
    (hT : 0 ≤ T) (hb : IntervalIntegrable b volume 0 T) :
    System A (primitive b) 0 x y T u (v - primitive b) := by
  have he : EqOn (v - primitive b) (fun t => y + primitive (fun s => A (u s)) t)
      (Icc 0 T) := by
    intro t ht
    rw [Pi.sub_apply, h.momentum t ht, integral_split h.continuous_position hb ht,
      ← add_assoc, add_sub_cancel_right]
  refine ⟨h.position, ?_, ?_, ?_⟩
  · simpa using he (show (0 : ℝ) ∈ Icc 0 T from ⟨le_rfl, hT⟩)
  · intro t ht
    rw [Pi.sub_apply, sub_add_cancel]
    exact h.first t ht
  · intro t ht
    have hi := (primitive_deriv (A.continuous.comp_continuousOn
      h.continuous_position) ht).const_add y
    rw [Pi.zero_apply, add_zero]
    exact hi.congr (fun _ hs => he hs) (he ht)

theorem Mild.continuous_velocity (h : Mild A b x y T u v)
    (hT : 0 ≤ T) (hb : IntervalIntegrable b volume 0 T) :
    ContinuousOn v (Icc 0 T) := by
  simpa using (h.corrected hT hb).continuous_velocity.add (primitive_continuous hT hb)

theorem Mild.classical (h : Mild A b x y T u v) (hT : 0 ≤ T)
    (hb : ContinuousOn b (Icc 0 T)) : System A 0 b x y T u v := by
  have hi : IntervalIntegrable b volume 0 T := by
    apply ContinuousOn.intervalIntegrable
    rwa [uIcc_of_le hT]
  have hw := h.corrected hT hi
  refine ⟨h.position, by simpa using hw.velocity, ?_, ?_⟩
  · intro t ht
    simpa using h.first t ht
  · intro t ht
    simpa using (hw.second t ht).add (primitive_deriv hb ht)

theorem System.mild (h : System A (primitive b) 0 x y T u w)
    (hb : IntervalIntegrable b volume 0 T) : Mild A b x y T u (w + primitive b) := by
  refine ⟨h.position, h.first, ?_⟩
  intro t ht
  have hi : primitive (fun s => A (u s)) t = w t - w 0 := by
    have hsub : Icc 0 t ⊆ Icc 0 T := Icc_subset_Icc_right ht.2
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht.1
      (h.continuous_velocity.mono hsub) ?_ ?_
    · intro s hs
      have hd := h.second s (hsub (Ioo_subset_Icc_self hs))
      rw [Pi.zero_apply, add_zero] at hd
      exact hd.hasDerivAt (Icc_mem_nhds hs.1 (hs.2.trans_le ht.2))
    · apply ContinuousOn.intervalIntegrable
      rw [uIcc_of_le ht.1]
      exact (A.continuous.comp_continuousOn h.continuous_position).mono hsub
  rw [Pi.add_apply, integral_split h.continuous_position hb ht, hi, h.velocity,
    ← add_assoc, add_comm y, sub_add_cancel]

theorem Mild.unique {u' v' : ℝ → E} (h : Mild A b x y T u v)
    (h' : Mild A b x y T u' v') (hT : 0 ≤ T) (hb : IntervalIntegrable b volume 0 T) :
    EqOn u u' (Icc 0 T) ∧ EqOn v v' (Icc 0 T) := by
  obtain ⟨hu, hw⟩ := (h.corrected hT hb).unique (h'.corrected hT hb)
    (primitive_continuous hT hb) continuousOn_const
  refine ⟨hu, fun t ht => ?_⟩
  simpa using congrArg (fun z => z + primitive b t) (hw ht)

theorem Mild.bound (h : Mild A b x y T u v) (hT : 0 ≤ T)
    (hb : IntervalIntegrable b volume 0 T) (hA : ‖A‖ ≤ L) (ht : t ∈ Icc 0 T) :
    ‖u t‖ + ‖v t‖ ≤ 2 * Real.exp (max 1 L * T) *
      (max ‖x‖ ‖y‖ + T * loadSize b T) + loadSize b T := by
  have h₀ : 0 ≤ loadSize b T := (norm_nonneg _).trans (primitive_bound hb ht)
  have hz (s : ℝ) (_ : s ∈ Icc 0 T) : ‖(0 : ℝ → E) s‖ ≤ loadSize b T := by simpa
  have hpair := (h.corrected hT hb).bound (primitive_continuous hT hb) continuousOn_const
    hA (le_max_left ‖x‖ ‖y‖) (le_max_right ‖x‖ ‖y‖) (fun _ => primitive_bound hb) hz ht
  obtain ⟨hu, hw⟩ := max_le_iff.mp hpair
  rw [Pi.sub_apply] at hw
  have hv := norm_sub_le_norm_sub_add_norm_sub (v t) (primitive b t) 0
  rw [sub_zero, sub_zero] at hv
  linarith [primitive_bound hb ht]

/-- Existence, uniqueness and quantitative stability including the
classical upgrade when the forcing function is continuous. -/
theorem solve_mild (A : E →L[ℝ] E) (x y : E) (hT : 0 ≤ T)
    (hb : IntervalIntegrable b volume 0 T) :
    ∃ u v : ℝ → E, Mild A b x y T u v ∧ ContinuousOn v (Icc 0 T) ∧
      (∀ z w, Mild A b x y T z w → EqOn z u (Icc 0 T) ∧ EqOn w v (Icc 0 T)) ∧
      (ContinuousOn b (Icc 0 T) → System A 0 b x y T u v) ∧
      ∀ t ∈ Icc 0 T, ‖u t‖ + ‖v t‖ ≤ 2 * Real.exp (max 1 ‖A‖ * T) *
        (max ‖x‖ ‖y‖ + T * loadSize b T) + loadSize b T := by
  have hsys := trajectory_system A (primitive_continuous hT hb)
    (show ContinuousOn (0 : ℝ → E) (Icc 0 T) from continuousOn_const) x y
  have h := hsys.mild hb
  exact ⟨_, _, h, h.continuous_velocity hT hb, fun _ _ h' => h'.unique h hT hb,
    h.classical hT, fun _ ht => h.bound hT hb le_rfl ht⟩

end NonLocalLib.Kernel.SecondOrder
