module

public import NonLocalLib.Kernel.MildEvolution
public import NonLocalLib.Kernel.Evolution
public import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# A horizon-independent estimate for a dissipative wave equation

For a self-adjoint dissipative generator add the squared displacement
and the remaining squared load to mechanical energy. The derivative
bound then contains no operator norm.
-/

@[expose] public section

open Set MeasureTheory
open scoped RealInnerProductSpace

noncomputable section

namespace NonLocalLib.Kernel.SecondOrder

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {T t X : ℝ} {A : E →L[ℝ] E} {x y : E} {u v b : ℝ → E}

/-- Squared L²-in-time size of an E-valued load. -/
def squaredLoad (b : ℝ → E) (T : ℝ) := primitive (fun s => ‖b s‖ ^ 2) T

/-- Graph energy including displacement. The potential term remains
visible in estimates as the spatial generator changes. -/
def waveEnergy (A : E →L[ℝ] E) (x y : E) : ℝ := ‖x‖ ^ 2 + ‖y‖ ^ 2 - ⟪A x,x⟫

theorem waveEnergy_lower (hdiss : ∀ z, ⟪A z,z⟫ ≤ 0) (x y : E) :
    ‖x‖ ^ 2 + ‖y‖ ^ 2 ≤ waveEnergy A x y :=
  by unfold waveEnergy; linarith [hdiss x]

theorem System.wave_energy (h : System A 0 b x y T u v)
    (hsym : ∀ z w, ⟪A z,w⟫ = ⟪z,A w⟫) (hdiss : ∀ z, ⟪A z,z⟫ ≤ 0)
    (hb : ContinuousOn b (Icc 0 T)) (ht : t ∈ Icc 0 T) :
    waveEnergy A (u t) (v t) ≤ (waveEnergy A x y + squaredLoad b T) * Real.exp (2 * t) := by
  let q := fun s => ‖b s‖ ^ 2
  let W := fun s => ‖u s‖ ^ 2 + ‖v s‖ ^ 2 - ⟪A (u s), u s⟫ +
    (primitive q T - primitive q s)
  have hT := ht.1.trans ht.2
  have hq : ContinuousOn q (Icc 0 T) := hb.norm.pow 2
  have hi : IntervalIntegrable q volume 0 T := by
    apply ContinuousOn.intervalIntegrable
    rwa [uIcc_of_le hT]
  have hmono (s : ℝ) (hs : s ∈ Icc 0 T) : primitive q s ≤ primitive q T :=
    intervalIntegral.integral_mono_interval le_rfl hs.1 hs.2
      (ae_of_all _ (fun _ => sq_nonneg _)) hi
  have hdom (s : ℝ) (hs : s ∈ Icc 0 T) : ‖u s‖ ^ 2 + ‖v s‖ ^ 2 ≤ W s := by
    unfold W
    linarith [hdiss (u s), hmono s hs]
  have hc : ContinuousOn W (Icc 0 T) := by
    have hu := h.continuous_position
    have hv := h.continuous_velocity
    exact (((hu.norm.pow 2).add (hv.norm.pow 2)).sub
      ((A.continuous.comp_continuousOn hu).inner hu)).add
        (continuousOn_const.sub (primitive_continuous hT hi))
  have hd (s : ℝ) (hs : s ∈ Icc 0 T) :
      HasDerivWithinAt W (2 * ⟪u s,v s⟫ + 2 * ⟪v s,b s⟫ - q s) (Icc 0 T) s := by
    have hu := h.first s hs
    rw [Pi.zero_apply, add_zero] at hu
    have hv := h.second s hs
    have ha := A.hasFDerivAt.comp_hasDerivWithinAt s hu
    have hp := (primitive_deriv hq hs).const_sub (primitive q T)
    have hw := ((hu.norm_sq.add hv.norm_sq).sub (ha.inner ℝ hu)).add hp
    have he : 2 * ⟪u s,v s⟫ + 2 * ⟪v s,A (u s) + b s⟫ -
        (⟪A (u s),v s⟫ + ⟪A (v s),u s⟫) + -q s =
        2 * ⟪u s,v s⟫ + 2 * ⟪v s,b s⟫ - q s := by
      rw [inner_add_right, hsym (v s) (u s), real_inner_comm (A (u s)) (v s)]
      ring
    rw [← he]
    exact hw
  have hgr : W t ≤ W 0 * Real.exp (2 * t) := by
    apply Evolution.integratingFactor ht.1 W (fun r => 2 * r)
      (hc.mono (Icc_subset_Icc_right ht.2)) (continuousOn_const.mul continuousOn_id)
      (mul_zero _)
    intro s hs
    have hs' : s ∈ Icc 0 T := ⟨hs.1.le, hs.2.le.trans ht.2⟩
    refine ⟨_, 2, (hd s hs').hasDerivAt (Icc_mem_nhds hs.1 (hs.2.trans_le ht.2)), ?_, ?_⟩
    · simpa using (hasDerivAt_id' s).const_mul (2 : ℝ)
    · have h₁ := real_inner_le_norm (u s) (v s)
      have h₂ := real_inner_le_norm (v s) (b s)
      unfold q
      nlinarith [hdom s hs', sq_nonneg (‖u s‖ - ‖v s‖), sq_nonneg (‖v s‖ - ‖b s‖),
        sq_nonneg ‖u s‖]
  have ht' : waveEnergy A (u t) (v t) ≤ W t :=
    le_add_of_nonneg_right (sub_nonneg.mpr (hmono t ht))
  have hz : W 0 = waveEnergy A x y + squaredLoad b T := by
    simp only [W, h.position, h.velocity, primitive_zero, sub_zero, waveEnergy, squaredLoad, q]
  rw [hz] at hgr
  exact ht'.trans hgr

theorem System.wave_bound (h : System A 0 b x y T u v)
    (hsym : ∀ z w, ⟪A z,w⟫ = ⟪z,A w⟫) (hdiss : ∀ z, ⟪A z,z⟫ ≤ 0)
    (hb : ContinuousOn b (Icc 0 T)) (hX : 0 ≤ X) (hx : ‖x‖ ^ 2 - ⟪A x,x⟫ ≤ X ^ 2)
    (ht : t ∈ Icc 0 T) :
    ‖u t‖ + ‖v t‖ ≤ 2 * Real.exp T * (X + ‖y‖ + √(squaredLoad b T)) := by
  let q := fun s => ‖b s‖ ^ 2
  have hl : 0 ≤ primitive q T :=
    intervalIntegral.integral_nonneg (ht.1.trans ht.2) (fun _ _ => sq_nonneg _)
  have hgr := h.wave_energy hsym hdiss hb ht
  have hlow := waveEnergy_lower hdiss (u t) (v t)
  have hz := waveEnergy_lower hdiss x y
  have h₀ : 0 ≤ waveEnergy A x y + squaredLoad b T :=
    add_nonneg ((add_nonneg (sq_nonneg _) (sq_nonneg _)).trans hz) hl
  have h0 : waveEnergy A x y + squaredLoad b T ≤ (X + ‖y‖ + √(primitive q T)) ^ 2 := by
    change ‖x‖ ^ 2 + ‖y‖ ^ 2 - ⟪A x,x⟫ + primitive q T ≤ _
    have hx' := mul_nonneg hX (norm_nonneg y)
    have hy' := mul_nonneg (add_nonneg hX (norm_nonneg y)) (Real.sqrt_nonneg (primitive q T))
    nlinarith [Real.sq_sqrt hl]
  have hsq : ‖u t‖ ^ 2 + ‖v t‖ ^ 2 ≤
      (Real.exp T * (X + ‖y‖ + √(primitive q T))) ^ 2 := by
    refine (hlow.trans hgr).trans ?_
    rw [mul_pow, ← Real.exp_natCast_mul, Nat.cast_ofNat]
    rw [mul_comm (waveEnergy A x y + squaredLoad b T)]
    exact mul_le_mul (Real.exp_le_exp.mpr (by linarith [ht.2])) h0
      h₀
      (Real.exp_pos _).le
  have hpos : 0 ≤ Real.exp T * (X + ‖y‖ + √(primitive q T)) := by positivity
  have hu := (sq_le_sq₀ (norm_nonneg (u t)) hpos).mp
    ((le_add_of_nonneg_right (sq_nonneg ‖v t‖)).trans hsq)
  have hv := (sq_le_sq₀ (norm_nonneg (v t)) hpos).mp
    ((le_add_of_nonneg_left (sq_nonneg ‖u t‖)).trans hsq)
  change ‖u t‖ + ‖v t‖ ≤ 2 * Real.exp T * (X + ‖y‖ + √(primitive q T))
  linarith

end NonLocalLib.Kernel.SecondOrder
