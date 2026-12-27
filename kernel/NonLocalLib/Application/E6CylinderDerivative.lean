module

public import NonLocalLib.Application.E6CylinderSlices
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Differentiating the base test in L²
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.E6Cylinder
open MeasureTheory Filter Topology Set Metric
open scoped ENNReal NNReal RealInnerProductSpace ContDiff

variable {X : Type*} [MeasurableSpace X] {ν : Measure X} [IsFiniteMeasure ν]
    {p q : ℝ → Base ν} {F G : ℝ → X → ℝ} {B : ℝ}

theorem continuity (hq : ∀ t, ⇑(q t) =ᵐ[ν] G t)
    (hb : ∀ t x, ‖G t x‖ ≤ B)
    (hc : ∀ x, Continuous (fun t => G t x)) : Continuous q := by
  have h₁ (t : ℝ) : ∀ᵐ x ∂ν, ‖q t x‖ ≤ B := by
    filter_upwards [hq t] with x hx
    rw [hx]
    exact hb t x
  apply continuous_iff_seqContinuous.mpr
  intro u a ha
  refine strong_of_point (F := fun i => q (u i)) (fun _ => h₁ _) (h₁ a) ?_
  filter_upwards [hq a,ae_all_iff.mpr (fun i => hq (u i))] with x hx he
  rw [hx]
  exact (((hc x).tendsto a).comp ha).congr' (Eventually.of_forall fun n => (he n).symm)

theorem absolute_quotient {p q : ℝ → ℝ} (hB : 0 ≤ B) (hp : ∀ t, HasDerivAt p (q t) t)
    (hb : ∀ t, ‖q t‖ ≤ B) (t h : ℝ) : ‖forward p h t‖ ≤ B := by
  rcases eq_or_ne h 0 with rfl|hh
  · simpa [forward] using hB
  have he := (convex_univ (𝕜 := ℝ) (E := ℝ)).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun t _ => (hp t).hasDerivWithinAt) (fun t _ => hb t)
    (mem_univ t) (mem_univ (t+h))
  rw [add_sub_cancel_left] at he
  rw [forward,norm_smul,norm_inv,inv_mul_le_iff₀ (norm_pos_iff.mpr hh),mul_comm ‖h‖]
  exact he

theorem derivative (hp : ∀ t, ⇑(p t) =ᵐ[ν] F t) (hq : ∀ t, ⇑(q t) =ᵐ[ν] G t)
    (hB : 0 ≤ B) (hb : ∀ t x, ‖G t x‖ ≤ B)
    (hd : ∀ t x, HasDerivAt (fun s => F s x) (G t x) t) (t : ℝ) :
    HasDerivAt p (q t) t := by
  rw [hasDerivAt_iff_tendsto_slope_zero,tendsto_iff_seq_tendsto]
  intro d hd'
  have he (n : ℕ) : ⇑(forward p (d n) t) =ᵐ[ν]
      fun x => forward (fun s => F s x) (d n) t := by
    filter_upwards [Lp.coeFn_smul (d n)⁻¹ (p (t + d n) - p t),
      Lp.coeFn_sub (p (t+d n)) (p t),hp (t+d n),hp t] with x hx hy hz hw
    simp only [forward,hx,Pi.smul_apply,hy,Pi.sub_apply,hz,hw]
  refine strong_of_point (F := fun n => forward p (d n) t) (D := B) ?_ ?_ ?_
  · intro n
    filter_upwards [he n] with x hx
    rw [hx]
    exact absolute_quotient (p := fun s => F s x) (q := fun s => G s x)
      hB (fun s => hd s x) (fun s => hb s x) t (d n)
  · filter_upwards [hq t] with x hx
    rw [hx]
    exact hb t x
  filter_upwards [hq t,ae_all_iff.mpr he] with x hx hy
  rw [hx]
  exact ((hd t x).tendsto_slope_zero.comp hd').congr' (Eventually.of_forall fun n => (hy n).symm)

end NonLocalLib.Application.E6Cylinder
