module

public import NonLocalLib.Kernel.WaveEstimate
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Transport and convergence of wave equations

A bounded intertwining operator commutes with the integrated equation
even for time-integrable data. For a classical comparison field,
a residual estimate controls displacement, velocity and the varying
potential energy with a constant independent of the generator norm.
-/

@[expose] public section

open Set MeasureTheory Filter
open scoped RealInnerProductSpace Topology

noncomputable section

namespace NonLocalLib.Kernel.SecondOrder

section Transport

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    {T : ℝ} {A : E →L[ℝ] E} {B : F →L[ℝ] F} {x y : E} {u v b : ℝ → E}

/-- Transport the integrated momentum law across two compatible operators. -/
theorem Mild.intertwine (h : Mild A b x y T u v) (hb : IntervalIntegrable b volume 0 T)
    (P : E →L[ℝ] F) (hc : ∀ z, P (A z) = B (P z)) :
    Mild B (P ∘ b) (P x) (P y) T (P ∘ u) (P ∘ v) := by
  refine ⟨congrArg P h.position, fun t ht =>
    P.hasFDerivAt.comp_hasDerivWithinAt t (h.first t ht), ?_⟩
  intro t ht
  have hst : uIcc 0 t ⊆ uIcc 0 T := by
    rw [uIcc_of_le ht.1, uIcc_of_le (ht.1.trans ht.2)]
    exact Icc_subset_Icc_right ht.2
  have hi : IntervalIntegrable (fun s => A (u s)) volume 0 t := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le ht.1]
    exact (A.continuous.comp_continuousOn h.continuous_position).mono
      (Icc_subset_Icc_right ht.2)
  have hsum : IntervalIntegrable (fun s => A (u s) + b s) volume 0 t := hi.add (hb.mono_set hst)
  rw [Function.comp_apply, h.momentum t ht, map_add, ← P.intervalIntegral_comp_comm hsum]
  simp only [map_add, hc, Function.comp_apply]

end Transport

section Residual

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {T : ℝ} {A : E →L[ℝ] E} {x y : E} {u v z w b g : ℝ → E}

/-- A classical reference trajectory. Its acceleration minus the load
may come from an unbounded local operator. Only its values are used. -/
structure Reference (g b : ℝ → E) (x y : E) (T : ℝ) (z w : ℝ → E) : Prop where
  position : z 0 = x
  velocity : w 0 = y
  first : ∀ t ∈ Icc 0 T, HasDerivWithinAt z (w t) (Icc 0 T) t
  second : ∀ t ∈ Icc 0 T, HasDerivWithinAt w (g t + b t) (Icc 0 T) t
  force : ContinuousOn g (Icc 0 T)

def mismatch (A : E →L[ℝ] E) (z g : ℝ → E) (s : ℝ) := A (z s) - g s

def discrepancy (A : E →L[ℝ] E) (u v z w : ℝ → E) (s : ℝ) :=
  waveEnergy A (u s - z s) (v s - w s)

theorem Reference.continuous (h : Reference g b x y T z w) :
    ContinuousOn (mismatch A z g) (Icc 0 T) := by
  have hz : ContinuousOn z (Icc 0 T) := fun s hs => (h.first s hs).continuousWithinAt
  exact (A.continuous.comp_continuousOn hz).sub h.force

theorem System.difference (h : System A 0 b x y T u v) (r : Reference g b x y T z w) :
    System A 0 (mismatch A z g) 0 0 T (u - z) (v - w) := by
  refine ⟨by simp [h.position, r.position], by simp [h.velocity, r.velocity], ?_, ?_⟩
  · intro t ht
    simpa using (h.first t ht).sub (r.first t ht)
  · intro t ht
    have hd := (h.second t ht).sub (r.second t ht)
    rw [add_sub_add_right_eq_sub] at hd
    rw [Pi.sub_apply, map_sub, mismatch, sub_add_sub_cancel]
    exact hd

theorem integrated_discrepancy (h : System A 0 b x y T u v)
    (r : Reference g b x y T z w) (hT : 0 ≤ T)
    (hsym : ∀ a c, ⟪A a,c⟫ = ⟪a,A c⟫) (hdiss : ∀ a, ⟪A a,a⟫ ≤ 0) :
    (∫ s in (0 : ℝ)..T, discrepancy A u v z w s) ≤
      T * Real.exp (2 * T) * squaredLoad (mismatch A z g) T := by
  have he := h.difference r
  have hc : ContinuousOn (discrepancy A u v z w) (Icc 0 T) := by
    have hu := he.continuous_position
    have hv := he.continuous_velocity
    exact ((hu.norm.pow 2).add (hv.norm.pow 2)).sub
      ((A.continuous.comp_continuousOn hu).inner hu)
  have hi : IntervalIntegrable (discrepancy A u v z w) volume 0 T := by
    apply ContinuousOn.intervalIntegrable
    rwa [uIcc_of_le hT]
  let Q := squaredLoad (mismatch A z g) T
  have hQ : 0 ≤ Q := intervalIntegral.integral_nonneg hT (fun _ _ => sq_nonneg _)
  have hpoint (s : ℝ) (hs : s ∈ Icc 0 T) :
      discrepancy A u v z w s ≤ Q * Real.exp (2 * T) := by
    have hgr := he.wave_energy hsym hdiss r.continuous hs
    have hz : waveEnergy A 0 0 = 0 := by simp [waveEnergy]
    rw [hz, zero_add] at hgr
    exact hgr.trans (mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hs.2 (by norm_num))) hQ)
  refine (intervalIntegral.integral_mono_on hT hi intervalIntegrable_const hpoint).trans_eq ?_
  rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul]
  unfold Q
  ring

theorem converge {ι : Type*} {l : Filter ι} {A : ι → E →L[ℝ] E} {u v : ι → ℝ → E}
    (h : ∀ i, System (A i) 0 b x y T (u i) (v i))
    (r : Reference g b x y T z w) (hT : 0 ≤ T)
    (hsym : ∀ i a c, ⟪A i a,c⟫ = ⟪a,A i c⟫)
    (hdiss : ∀ i a, ⟪A i a,a⟫ ≤ 0)
    (hr : Tendsto (fun i => squaredLoad (mismatch (A i) z g) T) l (𝓝 0)) :
    Tendsto (fun i => ∫ s in (0 : ℝ)..T, discrepancy (A i) (u i) (v i) z w s) l (𝓝 0) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (show Tendsto (fun i => T * Real.exp (2 * T) * squaredLoad (mismatch (A i) z g) T)
      l (𝓝 0) by simpa using hr.const_mul (T * Real.exp (2 * T))) ?_
    (fun i => integrated_discrepancy (h i) r hT (hsym i) (hdiss i))
  intro i
  apply intervalIntegral.integral_nonneg hT
  intro s _
  exact (add_nonneg (sq_nonneg _) (sq_nonneg _)).trans (waveEnergy_lower (hdiss i) _ _)

end Residual

end NonLocalLib.Kernel.SecondOrder
