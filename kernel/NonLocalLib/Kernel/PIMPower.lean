module

public import NonLocalLib.Kernel.Trajectory
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum

/-!
# Integrating energy production through a zero-energy state

A force error with constant norm bound B contributes at most B t
to the square root of the energy. The error need not have a sign.
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Kernel.PIMPower
open Set Topology Filter
open scoped RealInnerProductSpace

variable {T : ℝ} {E D : ℝ → ℝ}

theorem integrate (ht : 0 ≤ T) (hE : ∀ t ∈ Icc 0 T, 0 ≤ E t)
    (hd : ∀ t ∈ Icc 0 T, HasDerivWithinAt E (D t) (Icc 0 T) t)
    (hc : ContinuousOn D (Icc 0 T)) {g : ℝ → ℝ}
    (hg : ContinuousOn g (Icc 0 T)) (hp : ∀ t ∈ Icc 0 T, 0 ≤ g t)
    (hb : ∀ t ∈ Icc 0 T, D t ≤ g t * (2 * √(E t))) :
    √(E T) ≤ √(E 0) + ∫ s in (0 : ℝ)..T, g s := by
  have ec : ContinuousOn E (Icc 0 T) := fun t ht' => (hd t ht').continuousWithinAt
  have aux (δ : ℝ) (hδ : 0 < δ) :
      √(δ + E T) ≤ √(δ + E 0) + ∫ s in (0 : ℝ)..T, g s := by
    let q (s : ℝ) := 2 * √(δ + E s)
    have hq (s : ℝ) (hs : s ∈ Icc 0 T) : 0 < q s :=
      mul_pos (by norm_num) (Real.sqrt_pos_of_pos (add_pos_of_pos_of_nonneg hδ (hE s hs)))
    have dq (s : ℝ) (hs : s ∈ Icc 0 T) :
        HasDerivWithinAt (fun t => √(δ + E t)) (D s / q s) (Icc 0 T) s :=
      ((hd s hs).const_add δ).sqrt (add_pos_of_pos_of_nonneg hδ (hE s hs)).ne'
    have qc : ContinuousOn q (Icc 0 T) :=
      continuousOn_const.mul (continuousOn_const.add ec).sqrt
    have ic : ContinuousOn (fun s => D s / q s) (Icc 0 T) :=
      hc.div qc (fun s hs => (hq s hs).ne')
    have ie := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht
      ((show ContinuousOn (fun t => δ + E t) (Icc 0 T) from continuousOn_const.add ec).sqrt)
      (fun s hs => (dq s (Ioo_subset_Icc_self hs)).hasDerivAt (Icc_mem_nhds hs.1 hs.2))
      ((show ContinuousOn (fun s => D s / q s) (uIcc 0 T) by rwa [uIcc_of_le ht]).intervalIntegrable)
    rw [add_comm (√(δ + E 0)), ← sub_le_iff_le_add, ← ie]
    apply intervalIntegral.integral_mono_on ht
      ((show ContinuousOn (fun s => D s / q s) (uIcc 0 T) by rwa [uIcc_of_le ht]).intervalIntegrable) ((show ContinuousOn g (uIcc 0 T) by rwa [uIcc_of_le ht]).intervalIntegrable)
    intro s hs
    apply (div_le_iff₀ (hq s hs)).mpr
    refine (hb s hs).trans (mul_le_mul_of_nonneg_left ?_ (hp s hs))
    exact mul_le_mul_of_nonneg_left
      (Real.sqrt_le_sqrt (le_add_of_nonneg_left hδ.le)) (by norm_num)
  have hz : Tendsto id (𝓝[>] (0 : ℝ)) (𝓝 0) := tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
  have h := le_of_tendsto_of_tendsto
    (hz.add_const (E T)).sqrt
    (((hz.add_const (E 0)).sqrt).add_const (∫ s in (0 : ℝ)..T, g s))
    (show ∀ᶠ δ in 𝓝[>] (0 : ℝ), √(δ + E T) ≤ √(δ + E 0) + ∫ s in (0 : ℝ)..T, g s from
      Filter.Eventually.mono self_mem_nhdsWithin fun δ hδ => aux δ hδ)
  simpa only [zero_add] using h

/-- Energy inequality for an external load b and an additive force
error σ. The velocity bound holds for kinetic energy ‖v‖²/2 and any
nonnegative potential. -/
theorem withError {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {v b σ : ℝ → H} {B t : ℝ} (ht : t ∈ Icc 0 T) (hB : 0 ≤ B)
    (hv : ContinuousOn v (Icc 0 T)) (hb : ContinuousOn b (Icc 0 T))
    (hc : ContinuousOn σ (Icc 0 T)) (hr : ∀ s ∈ Icc 0 T, ‖σ s‖ ≤ B)
    (hk : ∀ s ∈ Icc 0 T, ‖v s‖^2 ≤ 2 * E s)
    (hd : ∀ s ∈ Icc 0 T, HasDerivWithinAt E ⟪b s + σ s, v s⟫ (Icc 0 T) s) :
    E t ≤ (√(E 0) + T * B + ∫ s in (0 : ℝ)..T, ‖b s‖)^2 := by
  have sub : Icc 0 t ⊆ Icc 0 T := Icc_subset_Icc_right ht.2
  have hT := ht.1.trans ht.2
  have he (s : ℝ) (hs : s ∈ Icc 0 T) : 0 ≤ E s := by
    linarith only [hk s hs, sq_nonneg ‖v s‖]
  have hprod (s : ℝ) (hs : s ∈ Icc 0 t) :
      ⟪b s + σ s, v s⟫ ≤ (B + ‖b s‖) * (2 * √(E s)) := by
    have h₁ : ‖b s + σ s‖ ≤ B + ‖b s‖ := by
      linarith only [hr s (sub hs), norm_add_le (b s) (σ s)]
    have h₂ : ‖v s‖ ≤ 2 * √(E s) := by
      have hp := he s (sub hs)
      have hh : ‖v s‖^2 ≤ (2 * √(E s))^2 := by
        rw [mul_pow, Real.sq_sqrt hp]
        linarith only [hk s (sub hs), hp]
      exact le_of_sq_le_sq hh (by positivity)
    exact (real_inner_le_norm _ _).trans (mul_le_mul h₁ h₂ (norm_nonneg _) (by positivity))
  have hg : ContinuousOn (fun s => B + ‖b s‖) (Icc 0 T) := continuousOn_const.add hb.norm
  have hi := integrate ht.1 (fun s hs => he s (sub hs))
    (fun s hs => (hd s (sub hs)).mono sub) (((hb.add hc).inner hv).mono sub)
    (hg.mono sub) (fun s _ => add_nonneg hB (norm_nonneg _)) hprod
  have ib : IntervalIntegrable (fun s => ‖b s‖) MeasureTheory.volume 0 T :=
    (show ContinuousOn (fun s => ‖b s‖) (uIcc 0 T) by rw [uIcc_of_le hT]; exact hb.norm).intervalIntegrable
  have him := intervalIntegral.integral_mono_interval le_rfl ht.1 ht.2
    (f := fun s => B + ‖b s‖)
    (Filter.Eventually.of_forall fun s => add_nonneg hB (norm_nonneg _))
    (intervalIntegrable_const.add ib)
  rw [intervalIntegral.integral_add intervalIntegrable_const ib,
    intervalIntegral.integral_const, sub_zero, smul_eq_mul] at him
  have hsq := pow_le_pow_left₀ (Real.sqrt_nonneg _)
    (hi.trans (add_le_add le_rfl him)) 2
  rw [Real.sq_sqrt (he t ht), ← add_assoc] at hsq
  exact hsq

#print axioms withError

end NonLocalLib.Kernel.PIMPower
