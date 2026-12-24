module

public import NonLocalLib.Kernel.Synthesis
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Cubic reactions in the weighted Fourier algebra

The equation is interpreted almost everywhere. The cubic of the
continuous representative agrees with the cubic of the L² function.
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Kernel.FourierWeight
open MeasureTheory Filter Real
attribute [local instance] NonLocalLib.Kernel.FourierWeight.period

def polynomial (z : ℂ) (a : ℤ → ℂ) (n : ℤ) :=
  z * (a n - mix (mix a a) a n)

def reaction (z : ℂ) (u : Circle → ℂ) (x : Circle) := z * (u x - (u x)^3)

variable {a : ℤ → ℂ} {k : ℕ}

theorem polynomial_abs (z : ℂ) (ha : Absolute k a) : Absolute k (polynomial z a) :=
  (ha.sub ((ha.mixed ha).mixed ha)).scale z

theorem evaluate (z : ℂ) (ha : Absolute 0 a) :
    series (polynomial z a) = reaction z (series a) := by
  funext x
  unfold polynomial reaction
  have h := ha.mixed ha
  rw [series_scale,series_sub ha.norm (h.mixed ha).norm,product h.norm ha.norm,
    product ha.norm ha.norm]
  ring

theorem reaction_coeff (z : ℂ) (u : Space) (ha : Absolute 0 (AddCircle.fourierCoeff u)) :
    AddCircle.fourierCoeff (reaction z u) = polynomial z (AddCircle.fourierCoeff u) := by
  have e : reaction z u =ᵐ[AddCircle.haarAddCircle]
      series (polynomial z (AddCircle.fourierCoeff u)) := by
    rw [evaluate z ha]
    filter_upwards [reconstruct u ha.norm] with x hx
    unfold reaction
    rw [hx]
  exact (AddCircle.fourierCoeff_congr_ae e).trans (series_coeff (polynomial_abs z ha).norm)

theorem square (u : Space) : Sobolev 0 (AddCircle.fourierCoeff u) := by
  simpa only [Sobolev,rpow_zero,one_mul] using (AddCircle.hasSum_sq_fourierCoeff u).summable

theorem bounded_force (z : ℂ) (u : Space) {B : ℝ}
    (bound : ∀ᵐ x ∂AddCircle.haarAddCircle, ‖u x‖ ≤ B) :
    Sobolev 0 (AddCircle.fourierCoeff (reaction z u)) := by
  have hi : MemLp (reaction z u) 2 AddCircle.haarAddCircle := by
    have hf := (Lp.memLp u).aestronglyMeasurable
    have hm : AEStronglyMeasurable (reaction z u) AddCircle.haarAddCircle :=
      (show Continuous (fun w : ℂ => z * (w - w^3)) from
        continuous_const.mul (continuous_id.sub (continuous_id.pow 3))).comp_aestronglyMeasurable hf
    apply MemLp.of_bound hm (‖z‖ * (B+B^3))
    filter_upwards [bound] with x hx
    rw [reaction,norm_mul]
    apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
    apply (norm_sub_le _ _).trans
    rw [norm_pow]
    exact add_le_add hx (pow_le_pow_left₀ (norm_nonneg _) hx _)
  rw [← AddCircle.fourierCoeff_congr_ae hi.coeFn_toLp]
  exact square _

end NonLocalLib.Kernel.FourierWeight
