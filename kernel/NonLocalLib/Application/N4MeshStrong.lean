module

public import NonLocalLib.Application.N4MeshCompletion
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# A bounded L² recovery sequence with almost everywhere convergence
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.N4.Conforming
open MeasureTheory Filter Topology Set Metric
open Real
open scoped ENNReal NNReal Classical BigOperators


/-- If squared norms are bounded by the squared norm of the pointwise limit,
the convergence is strong. A clipped parallelogram identity suffices. -/
theorem strong_sq {X : Type*} [MeasurableSpace X] {ν : Measure X}
    {a : X → ℝ} {b : ℕ → X → ℝ} (ha : MemLp a 2 ν) (hb : ∀ n, MemLp (b n) 2 ν)
    (le : ∀ n, (∫ x, b n x ^ 2 ∂ν) ≤ ∫ x, a x ^ 2 ∂ν)
    (ht : ∀ᵐ x ∂ν, Tendsto (fun n => b n x) atTop (𝓝 (a x))) :
    Tendsto (fun n => ∫ x, (a x-b n x)^2 ∂ν) atTop (𝓝 0) := by
  let F := fun n x => min ((a x+b n x)^2) (4*a x^2)
  let G := fun x => 4*a x^2
  have hG : Integrable G ν := ha.integrable_sq.const_mul _
  have hm (n : ℕ) : ∀ᵐ x ∂ν, ‖F n x‖ ≤ G x := by
    refine Eventually.of_forall fun x => ?_
    rw [Real.norm_of_nonneg (show 0 ≤ F n x by unfold F;positivity)]
    exact min_le_right _ _
  have hi (n : ℕ) : Integrable (F n) ν :=
    hG.mono' (continuous_min.comp_aestronglyMeasurable
      ((ha.add (hb n)).integrable_sq.1.prodMk hG.1)) (hm n)
  have hlim : Tendsto (fun n => ∫ x, F n x ∂ν) atTop (𝓝 (∫ x, G x ∂ν)) := by
    apply tendsto_integral_of_dominated_convergence G
      (fun n => (hi n).aestronglyMeasurable) hG hm
    filter_upwards [ht] with x hx
    have h := (((tendsto_const_nhds (x := a x)).add hx).pow 2).min
      (tendsto_const_nhds (x := 4*a x^2))
    rw [show (a x+a x)^2 = 4*a x^2 by ring,min_self] at h
    exact h
  have he := (tendsto_const_nhds (x := ∫ x, G x ∂ν)).sub hlim
  rw [sub_self] at he
  refine squeeze_zero (fun _ => integral_nonneg fun _ => sq_nonneg _) (fun n => ?_) he
  have h : (∫ x, (a x-b n x)^2 ∂ν) + (∫ x, F n x ∂ν) ≤
      2*((∫ x, a x^2 ∂ν)+(∫ x, b n x^2 ∂ν)) := by
    have hsub : Integrable (fun x => (a x-b n x)^2) ν := (ha.sub (hb n)).integrable_sq
    rw [← integral_add hsub (hi n),
      ← integral_add ha.integrable_sq (hb n).integrable_sq,← integral_const_mul]
    apply integral_mono (hsub.add (hi n))
      ((ha.integrable_sq.add (hb n).integrable_sq).const_mul _)
    intro x
    change (a x-b n x)^2+F n x ≤ 2*(a x^2+b n x^2)
    have l : F n x ≤ (a x+b n x)^2 := min_le_left _ _
    linarith only [l]
  simp only [G,integral_const_mul]
  linarith only [h,le n]

end NonLocalLib.Application.N4.Conforming
