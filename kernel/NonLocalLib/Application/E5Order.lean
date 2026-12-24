module

public import NonLocalLib.Kernel.OrderGap
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Tactic.Linarith

/-!
# E5 · Order contraction and the nonzero branch

De Pablo, Quirós, Rodríguez and Vázquez, arXiv:1001.2383v1,
Theorems 2.2, 5.2 and 5.3, PDF pp. 6, 17–19.
-/

public section
namespace NonLocalLib.Application.E5Order
open MeasureTheory NonLocalLib.Kernel.OrderGap Real Set

variable {X : Type*} [MeasurableSpace X] {μ : Measure X}

theorem one_side {f g u v w : X → ℝ}
    (hf : Integrable f μ) (hg : Integrable g μ)
    (hu : Integrable u μ) (hv : Integrable v μ) (hw : Integrable w μ)
    (huw : u ≤ᵐ[μ] w) (hvw : v ≤ᵐ[μ] w)
    (mass : (∫ x, w x ∂μ) = ∫ x, max (f x) (g x) ∂μ)
    (mv : (∫ x, v x ∂μ) = ∫ x, g x ∂μ) :
    gap μ u v ≤ gap μ f g := by
  have hfg : Integrable (fun x => max (f x) (g x)) μ := hf.sup hg
  have h : gap μ u v ≤ ∫ x, (w - v) x ∂μ := by
    apply integral_mono_ae (NonLocalLib.Kernel.SignTest.integrable_plus (hu.sub hv)) (hw.sub hv)
    filter_upwards [huw, hvw] with x hx hy
    exact max_le (sub_le_sub hx le_rfl) (sub_nonneg.mpr hy)
  refine h.trans_eq ?_
  rw [show (∫ x, (w - v) x ∂μ) = (∫ x, w x ∂μ) - ∫ x, v x ∂μ from integral_sub hw hv,
    mass, mv, ← integral_sub hfg hg]
  apply integral_congr_ae
  filter_upwards with x
  simp only [Pi.sub_apply]
  rcases le_total (f x) (g x) with hle | hle
  · rw [max_eq_right hle, max_eq_right (sub_nonpos.mpr hle), sub_self]
  · rw [max_eq_left hle, max_eq_left (sub_nonneg.mpr hle)]

-- claim: E5-t2-2@1
/-- Derive the full L¹ contraction from comparison with a third solution
started at the pointwise maximum and conservation of the three masses.
Those comparisons and conservation are inputs. This does not assert
strict positivity for zero data or establish regularity. -/
theorem contract_of_max {f g u v w : X → ℝ}
    (hf : Integrable f μ) (hg : Integrable g μ)
    (hu : Integrable u μ) (hv : Integrable v μ) (hw : Integrable w μ)
    (huw : u ≤ᵐ[μ] w) (hvw : v ≤ᵐ[μ] w)
    (mass : (∫ x, w x ∂μ) = ∫ x, max (f x) (g x) ∂μ)
    (mu : (∫ x, u x ∂μ) = ∫ x, f x ∂μ)
    (mv : (∫ x, v x ∂μ) = ∫ x, g x ∂μ) :
    distance μ u v ≤ distance μ f g := by
  rw [sum hu hv, sum hf hg]
  exact add_le_add (one_side hf hg hu hv hw huw hvw mass mv)
    (one_side hg hf hv hu hw hvw huw (by simpa only [max_comm] using mass) mu)

#print axioms contract_of_max

-- claim: E5-t5-2@2
/-- The positive-integral step on a fixed ball of the reflected
extension. A positive measurable weight preserves nontriviality
of an integrable nonnegative profile. The assumed lower estimate
for the weighted profile then gives a uniform pointwise bound on the
original profile. Finding such balls and proving the supersolution
estimate are separate. The zero solution is explicitly excluded. -/
theorem positive_from_reflection {w a : X → ℝ} {C : ℝ} (hC : 0 < C)
    (hw : 0 ≤ᵐ[μ] w) (hne : ¬ w =ᵐ[μ] 0)
    (ha : ∀ x, 0 < a x ∧ a x ≤ 1) (hi : Integrable (fun x => a x * w x) μ)
    (lower : ∀ x, C * (∫ y, a y * w y ∂μ) ≤ a x * w x) :
    ∃ c > (0 : ℝ), ∀ x, c ≤ w x := by
  have hnon : 0 ≤ᵐ[μ] (fun x => a x * w x) :=
    hw.mono fun x hx => mul_nonneg (ha x).1.le hx
  have hp : 0 < ∫ x, a x * w x ∂μ := by
    refine lt_of_le_of_ne (integral_nonneg_of_ae hnon) fun h => hne ?_
    filter_upwards [(integral_eq_zero_iff_of_nonneg_ae hnon hi).mp h.symm] with x hx
    exact (mul_eq_zero.mp hx).resolve_left (ha x).1.ne'
  refine ⟨_, mul_pos hC hp, fun x => ?_⟩
  have hx := (mul_pos hC hp).trans_le (lower x)
  exact (lower x).trans (mul_le_of_le_one_left (pos_of_mul_pos_right hx (ha x).1.le).le (ha x).2)

#print axioms positive_from_reflection

-- claim: E5-t5-3@1
/-- In the fast diffusion range bound the derivative of the inverse
constitutive law β(v) = v^(1/m) between strictly positive constants on
each positive compact value interval. The local bounds on the solution
and the regularity theorem for the transformed equation are inputs to
the paper's argument, not consequences claimed here. -/
theorem constitutive_bounds {m a b : ℝ} (hm : 0 < m) (hm1 : m < 1)
    (ha : 0 < a) (_hab : a ≤ b) :
    ∃ c C : ℝ, 0 < c ∧ ∀ v ∈ Icc a b, ∃ d ∈ Icc c C,
      HasDerivAt (fun z : ℝ => z ^ m⁻¹) d v := by
  have hi : 1 < m⁻¹ := one_lt_inv₀ hm |>.mpr hm1
  let D := fun z : ℝ => m⁻¹ * z ^ (m⁻¹ - 1)
  have hp := inv_pos.mpr hm
  refine ⟨D a, D b, mul_pos hp (rpow_pos_of_pos ha _), fun v hv => ⟨D v, ⟨?_, ?_⟩, ?_⟩⟩
  · exact mul_le_mul_of_nonneg_left (rpow_le_rpow ha.le hv.1 (sub_nonneg.mpr hi.le)) hp.le
  · exact mul_le_mul_of_nonneg_left
      (rpow_le_rpow (ha.le.trans hv.1) hv.2 (sub_nonneg.mpr hi.le)) hp.le
  · exact Real.hasDerivAt_rpow_const (Or.inl (ha.trans_le hv.1).ne')

#print axioms constitutive_bounds

end NonLocalLib.Application.E5Order
