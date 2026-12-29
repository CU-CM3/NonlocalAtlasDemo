module
public import NonLocalLib.Kernel.TubePairing
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Separating the probe in the surface part of the weak derivative
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Kernel.Slicing
open MeasureTheory Filter Topology Set Metric
open scoped ENNReal NNReal RealInnerProductSpace
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {e : E}
open Module
variable {k : ℕ}
variable {n : E} {J T : Set E} {N : E → E} {A : ℝ}
open NonLocalLib.Kernel.SliceLimit (Test jumps)
open scoped ContDiff
variable {a b : ℝ} {D : Set E} {w f g : E → ℝ}

variable {φ : ℝ → ℝ} {v : Screen e → ℝ}

theorem surface_pair_int (h : Oriented k J N) (hd : finrank ℝ E = k+1) (he : ‖e‖ = 1)
    (hg : Measurable g) (hi : Integrable g (projected k J N e))
    (hφ : Continuous φ) (hc : HasCompactSupport φ) :
    Integrable (surfacePairing J e g φ) volume := by
  have hy : Continuous (fun x : E => ⟪e,x⟫) := by fun_prop
  have hu := compact_factor hi hφ hc hy
  have hm := hg.mul (hφ.comp hy).measurable
  have hx := (h.signed hd he hm hu).1
  unfold surfacePairing
  convert hx using 1
  funext z
  simp only [lineIntegral,Function.comp_apply,Pi.mul_apply,height he]

theorem surface_pair_eq (h : Oriented k J N) (hd : finrank ℝ E = k+1) (he : ‖e‖ = 1)
    (hg : Measurable g) (hi : Integrable g (projected k J N e))
    (hφ : Continuous φ) (hc : HasCompactSupport φ) (hv : Continuous v)
    (hk : HasCompactSupport v) :
    (∫ x, g x * cylinder e v φ x ∂projected k J N e) =
      ∫ z, v z * surfacePairing J e g φ z := by
  have hy : Continuous (fun x : E => ⟪e,x⟫) := by fun_prop
  have hu := compact_factor (compact_factor hi hφ hc hy) hv hk (screenMap e).continuous
  have hm := (hg.mul (hφ.comp hy).measurable).mul (hv.comp (screenMap e).continuous).measurable
  have hx := (h.signed hd he hm hu).2
  have heq : (fun x => g x * cylinder e v φ x) =
      (fun x => g x * φ ⟪e,x⟫ * v (screenMap e x)) := by
    funext x; rw [cylinder]; ring
  simp only [lineIntegral,Function.comp_apply,Pi.mul_apply,height he,screen_point,integral_mul_const] at hx
  rw [heq,← hx]
  exact integral_congr_ae (Eventually.of_forall fun _ => mul_comm _ _)

#print axioms surface_pair_int
#print axioms surface_pair_eq

end NonLocalLib.Kernel.Slicing
