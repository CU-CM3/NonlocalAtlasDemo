module

public import NonLocalLib.Kernel.WaveEstimate
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

noncomputable section

open Set MeasureTheory Filter Topology Module
open scoped RealInnerProductSpace

namespace NonLocalLib.Application.P3.Moment
namespace Wave
open NonLocalLib.Kernel.SecondOrder

/-!
# P3 · A uniform energy bound for the forced frequency equation

The load need only be square integrable in time. Absolute continuity
is used for the kinetic energy, so the velocity need not be C¹.
-/

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {A B : E →L[ℝ] E} {x y : E}
    {T t : ℝ} {u v z w b : ℝ → E}

private theorem kinetic {f : ℝ → E} (hT : 0 ≤ T)
    (hf : IntervalIntegrable f volume 0 T)
    (hv : ∀ t ∈ Icc 0 T, v t = y + ∫ s in (0:ℝ)..t, f s) :
    AbsolutelyContinuousOnInterval (fun t => ‖v t‖^2) 0 T := by
  have component (L : E →L[ℝ] ℝ) :
      AbsolutelyContinuousOnInterval (fun t => L (v t)) 0 T := by
    have hi : IntervalIntegrable (fun s => L (f s)) volume 0 T :=
      ⟨L.integrable_comp hf.1,L.integrable_comp hf.2⟩
    have hc : ContDiffOn ℝ 1 (fun _ : ℝ => L y) (uIcc 0 T) := contDiffOn_const
    apply (hc.absolutelyContinuousOnInterval.fun_add
      (hi.absolutelyContinuousOnInterval_intervalIntegral (left_mem_uIcc (a := 0) (b := T)))).congr
    rw [uIcc_of_le hT]
    intro t ht
    have hs : uIcc 0 t ⊆ uIcc 0 T := by
      rw [uIcc_of_le ht.1,uIcc_of_le hT]
      exact Icc_subset_Icc_right ht.2
    dsimp only
    rw [hv t ht,map_add,L.intervalIntegral_comp_comm (hf.mono_set hs)]
  let e := stdOrthonormalBasis ℝ E
  have treatment (I : Finset (Fin (finrank ℝ E))) :
      AbsolutelyContinuousOnInterval (fun t => ∑ i ∈ I, ⟪e i,v t⟫^2) 0 T := by
    induction I using Finset.induction_on with
    | empty =>
      simp only [Finset.sum_empty]
      exact (show ContDiffOn ℝ 1 _ (uIcc 0 T) from contDiffOn_const).absolutelyContinuousOnInterval
    | @insert i I hi ih =>
      simp only [Finset.sum_insert hi,pow_two] at *
      have h : AbsolutelyContinuousOnInterval (fun t => ⟪e i,v t⟫) 0 T :=
        component (innerSL ℝ (e i))
      exact (h.fun_mul h).fun_add ih
  simpa only [e.sum_sq_inner_right] using treatment Finset.univ

private theorem drop (h : Mild A b x y T u v) (hT : 0 < T)
    (hs : ∀ z w, ⟪A z,w⟫ = ⟪z,A w⟫) (hd : ∀ z, ⟪A z,z⟫ ≤ 0)
    (hb : IntervalIntegrable b volume 0 T) :
    ∀ᵐ s, s ∈ Ioo 0 T →
      deriv (fun r => waveEnergy A (u r) (v r) * Real.exp (-2*r)) s ≤ ‖b s‖^2 := by
  have ha : IntervalIntegrable (fun s => A (u s) + b s) volume 0 T := by
    refine IntervalIntegrable.add ?_ hb
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le hT.le]
    exact A.continuous.comp_continuousOn h.continuous_position
  filter_upwards [ha.ae_hasDerivAt_integral] with s hs'
  intro hi
  have hp : s ∈ Icc 0 T := Ioo_subset_Icc_self hi
  have hu := (h.first s hp).hasDerivAt (Icc_mem_nhds hi.1 hi.2)
  have hv : HasDerivAt v (A (u s) + b s) s := by
    refine ((hs' (by rw [uIcc_of_le hT.le]; exact hp) 0 left_mem_uIcc).const_add y).congr_of_eventuallyEq ?_
    filter_upwards [Icc_mem_nhds hi.1 hi.2] with r hr
    exact h.momentum r hr
  have hA := A.hasFDerivAt.comp_hasDerivAt s hu
  have hq : HasDerivAt (fun r => waveEnergy A (u r) (v r))
      (2*⟪u s,v s⟫ + 2*⟪v s,b s⟫) s := by
    have eq : 2*⟪u s,v s⟫ + 2*⟪v s,b s⟫ =
        2*⟪u s,v s⟫ + 2*⟪v s,A (u s) + b s⟫ -
        (⟪A (u s),v s⟫ + ⟪A (v s),u s⟫) := by
      rw [inner_add_right,hs (v s) (u s),real_inner_comm (A (u s)) (v s)]
      ring
    rw [eq]
    exact (hu.norm_sq.add hv.norm_sq).sub (hA.inner ℝ hu)
  have he : HasDerivAt (fun r => Real.exp (-2*r)) (Real.exp (-2*s)*(-2)) s := by
    simpa using ((hasDerivAt_id' s).const_mul (-2:ℝ)).exp
  erw [(hq.mul he).deriv]
  have H : 2*⟪u s,v s⟫ + 2*⟪v s,b s⟫ - 2*waveEnergy A (u s) (v s) ≤ ‖b s‖^2 := by
    nlinarith only [waveEnergy_lower hd (u s) (v s),real_inner_le_norm (u s) (v s),
      real_inner_le_norm (v s) (b s),sq_nonneg (‖u s‖ - ‖v s‖),sq_nonneg (‖v s‖ - ‖b s‖),
      sq_nonneg ‖u s‖]
  refine le_trans (le_of_eq ?_) ((mul_le_mul_of_nonneg_right H (Real.exp_pos (-2*s)).le).trans
    (mul_le_of_le_one_right (sq_nonneg _) (Real.exp_le_one_iff.mpr (by linarith [hi.1]))))
  ring

theorem estimate (h : Mild A b x y T u v) (hT : 0 < T)
    (hs : ∀ z w, ⟪A z,w⟫ = ⟪z,A w⟫) (hd : ∀ z, ⟪A z,z⟫ ≤ 0)
    (hb : IntervalIntegrable b volume 0 T)
    (hb₂ : IntervalIntegrable (fun s => ‖b s‖^2) volume 0 T) (ht : t ∈ Icc 0 T) :
    waveEnergy A (u t) (v t) ≤ (waveEnergy A x y + squaredLoad b T) * Real.exp (2*T) := by
  let q := fun s => waveEnergy A (u s) (v s) * Real.exp (-2*s)
  have hu : ContDiffOn ℝ 1 u (uIcc 0 T) := by
    rw [uIcc_of_le hT.le,contDiffOn_one_iff_derivWithin (uniqueDiffOn_Icc hT)]
    refine ⟨fun s hs => (h.first s hs).differentiableWithinAt,?_⟩
    apply (h.continuous_velocity hT.le hb).congr
    exact fun s h₀ => (h.first s h₀).derivWithin (uniqueDiffOn_Icc hT s h₀)
  have hk := kinetic hT.le (show IntervalIntegrable (fun s => A (u s)+b s) volume 0 T from
    ((A.continuous.comp_continuousOn hu.continuousOn).intervalIntegrable).add hb) h.momentum
  have hp : ContDiffOn ℝ 1 (fun s => ⟪A (u s),u s⟫) (uIcc 0 T) :=
    (A.contDiff.comp_contDiffOn hu).inner ℝ hu
  have hf : ContDiffOn ℝ 1 (fun s : ℝ => Real.exp (-2*s)) (uIcc 0 T) := by fun_prop
  have hq : AbsolutelyContinuousOnInterval q 0 t := by
    apply (((((hu.norm_sq ℝ).absolutelyContinuousOnInterval).fun_add hk).fun_sub
      hp.absolutelyContinuousOnInterval).fun_mul hf.absolutelyContinuousOnInterval).mono
    rw [uIcc_of_le ht.1,uIcc_of_le hT.le]
    exact Icc_subset_Icc_right ht.2
  have sub : uIcc 0 t ⊆ uIcc 0 T := by
    rw [uIcc_of_le ht.1,uIcc_of_le hT.le]
    exact Icc_subset_Icc_right ht.2
  have bound : q t - q 0 ≤ squaredLoad b T := by
    rw [← hq.integral_deriv_eq_sub]
    refine le_trans ?_ (intervalIntegral.integral_mono_interval le_rfl ht.1 ht.2
      (ae_of_all _ fun _ => sq_nonneg _) hb₂)
    apply intervalIntegral.integral_mono_ae_restrict ht.1 hq.intervalIntegrable_deriv
      (hb₂.mono_set sub)
    filter_upwards [ae_restrict_mem measurableSet_Icc,ae_restrict_of_ae (show ∀ᵐ x : ℝ, x ≠ 0 from by simp [ae_iff]),
      ae_restrict_of_ae (show ∀ᵐ x : ℝ, x ≠ T from by simp [ae_iff]),ae_restrict_of_ae (drop h hT hs hd hb)] with s hs' h₀ h₁ hr
    exact hr ⟨lt_of_le_of_ne hs'.1 (Ne.symm h₀),lt_of_le_of_ne (hs'.2.trans ht.2) h₁⟩
  have h₀ : q 0 = waveEnergy A x y := by
    simp [q,h.position,h.momentum 0 (left_mem_Icc.mpr hT.le)]
  have lift : waveEnergy A (u t) (v t) * Real.exp (-2*t) ≤ waveEnergy A x y + squaredLoad b T := by
    rw [h₀] at bound
    exact (sub_le_iff_le_add.mp bound).trans_eq (add_comm _ _)
  rw [show -2*t = -(2*t) by ring,Real.exp_neg,← div_eq_mul_inv] at lift
  refine ((div_le_iff₀ (Real.exp_pos _)).mp lift).trans ?_
  have h₁ := (add_nonneg (sq_nonneg _) (sq_nonneg _)).trans (waveEnergy_lower hd x y)
  have h₂ : 0 ≤ squaredLoad b T :=
    intervalIntegral.integral_nonneg hT.le (fun _ _ => sq_nonneg _)
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith [ht.2])) (add_nonneg h₁ h₂)

omit [FiniteDimensional ℝ E] in
theorem difference (h : Mild A b x y T u v) (h' : Mild B b x y T z w)
    (hb : IntervalIntegrable b volume 0 T) :
    Mild A (fun s => A (z s) - B (z s)) 0 0 T (u-z) (v-w) := by
  refine ⟨by simp [h.position,h'.position],fun s hs => (h.first s hs).sub (h'.first s hs),?_⟩
  intro t ht
  rw [Pi.sub_apply,h.momentum t ht,h'.momentum t ht,zero_add,
    integral_split h.continuous_position hb ht,integral_split h'.continuous_position hb ht,
    add_sub_add_left_eq_sub,add_sub_add_right_eq_sub,primitive,primitive]
  have sub : uIcc 0 t ⊆ Icc 0 T := by
    rw [uIcc_of_le ht.1]
    exact Icc_subset_Icc_right ht.2
  rw [← intervalIntegral.integral_sub (f := fun s => A (u s)) (g := fun s => B (z s))
    ((A.continuous.comp_continuousOn h.continuous_position).mono sub).intervalIntegrable
    ((B.continuous.comp_continuousOn h'.continuous_position).mono sub).intervalIntegrable]
  apply intervalIntegral.integral_congr
  intro s _
  dsimp only [Pi.sub_apply]
  rw [map_sub]
  abel

omit [FiniteDimensional ℝ E] in
theorem wave_sub (hd : ∀ z, ⟪A z,z⟫ ≤ 0) (x y z w : E) :
    waveEnergy A (x-z) (y-w) ≤ 2 * (waveEnergy A x y + waveEnergy A z w) := by
  have low : 0 ≤ waveEnergy A (x+z) (y+w) :=
    (add_nonneg (sq_nonneg _) (sq_nonneg _)).trans (waveEnergy_lower hd _ _)
  simp only [waveEnergy,map_add,map_sub,norm_add_sq_real,norm_sub_sq_real,
    inner_add_left,inner_add_right,inner_sub_left,inner_sub_right] at low ⊢
  linarith

theorem time_bound {C : ℝ} (h : Mild A b x y T u v) (h' : Mild B b x y T z w)
    (hT : 0 ≤ T) (hb : IntervalIntegrable b volume 0 T) (hd : ∀ z, ⟪A z,z⟫ ≤ 0)
    (hu : ∀ s ∈ Icc 0 T, waveEnergy A (u s - z s) (v s - w s) ≤ C) :
    0 ≤ (∫ s in (0:ℝ)..T, waveEnergy A (u s - z s) (v s - w s)) ∧
    (∫ s in (0:ℝ)..T, waveEnergy A (u s - z s) (v s - w s)) ≤ T*C := by
  refine ⟨intervalIntegral.integral_nonneg hT (fun _ _ =>
    (add_nonneg (sq_nonneg _) (sq_nonneg _)).trans (waveEnergy_lower hd _ _)),?_⟩
  have hi : IntervalIntegrable (fun s => waveEnergy A (u s - z s) (v s - w s)) volume 0 T := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le hT]
    have a := h.continuous_position.sub h'.continuous_position
    have c := (h.continuous_velocity hT hb).sub (h'.continuous_velocity hT hb)
    exact ((a.norm.pow 2).add (c.norm.pow 2)).sub ((A.continuous.comp_continuousOn a).inner a)
  refine (intervalIntegral.integral_mono_on hT hi intervalIntegrable_const hu).trans_eq ?_
  simp

end Wave

end NonLocalLib.Application.P3.Moment
end
