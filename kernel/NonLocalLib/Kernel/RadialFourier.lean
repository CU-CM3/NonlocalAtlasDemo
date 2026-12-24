module

public import NonLocalLib.Kernel.RadialOrder
public import NonLocalLib.Kernel.L2Multiplier
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Radial first derivatives in weighted Fourier coordinates

The input in order t is the L² function W^t times the Fourier transform,
where W is the Japanese bracket in cycles per unit length. Conversion
from angular frequencies uses 2π. In order t−s the
same derivative therefore acts by the symbol divided by W^s.
-/

@[expose] public section

noncomputable section

open MeasureTheory Filter Topology Module Real
open scoped RealInnerProductSpace ComplexConjugate

namespace NonLocalLib.Kernel.RadialDerivative

open L2Multiplier Isotropic

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {k : ℝ → ℝ} {K : ℝ → ℝ → ℝ} {e : E}

/-- Complex Fourier data in an L² chart. -/
abbrev Data (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] :=
  Space (volume : Measure E)

def weight (ξ : E) := Real.sqrt (1 + ‖ξ‖ ^ 2)

omit [FiniteDimensional ℝ E] [InnerProductSpace ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem weight_pos (ξ : E) : 0 < weight ξ := by unfold weight; positivity

omit [FiniteDimensional ℝ E] [InnerProductSpace ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem le_weight (ξ : E) : ‖ξ‖ ≤ weight ξ := by
  unfold weight
  conv_lhs => rw [← Real.sqrt_sq (norm_nonneg ξ)]
  exact Real.sqrt_le_sqrt (le_add_of_nonneg_left zero_le_one)

def multiplier (s : ℝ) (a : E → ℝ) (ξ : E) : ℂ :=
  Complex.I * ((a ξ / weight ξ ^ s : ℝ) : ℂ)

omit [FiniteDimensional ℝ E] [InnerProductSpace ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- Exact conjugation between the order-t and order-(t−s) charts. -/
theorem chart (s t : ℝ) (a : E → ℝ) (ξ : E) (z : ℂ) :
    multiplier s a ξ * ((weight ξ ^ t : ℝ) * z) =
      (weight ξ ^ (t - s) : ℝ) * (Complex.I * (a ξ : ℂ) * z) := by
  rw [multiplier, Real.rpow_sub (weight_pos ξ)]
  push_cast
  ring

omit [FiniteDimensional ℝ E] [InnerProductSpace ℝ E] in
theorem multiplier_bound {a : E → ℝ} (ha : Measurable a) {s M : ℝ}
    (hM : 0 ≤ M) (h : ∀ ξ, |a ξ| ≤ M * weight ξ ^ s) :
    Bound M (multiplier s a) := by
  refine ⟨hM, ?_, fun ξ => ?_⟩
  · unfold multiplier weight
    fun_prop
  · have hξ := Real.rpow_pos_of_pos (weight_pos ξ) s
    rw [multiplier, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_div, abs_of_pos hξ]
    exact (div_le_iff₀ hξ).mpr (h ξ)

/-- Evaluate the angular amplitude at the Mathlib frequency. -/
def cycles (k : ℝ → ℝ) (e ξ : E) := amplitude k e ((2 * π) • ξ)

/-- Linear amplitude at cycles per unit length. -/
def localCycles (e ξ : E) := ⟪e, (2 * π) • ξ⟫

theorem measurable_cycles (hk : Measurable k) (e : E) : Measurable (cycles k e) :=
  (measurable_amplitude hk e).comp (measurable_const.smul measurable_id)

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem frequency_le (ξ : E) : ‖(2 * π) • ξ‖ ≤ (2 * π) * weight ξ := by
  rw [norm_smul, Real.norm_of_nonneg (by positivity : 0 ≤ 2 * π)]
  exact mul_le_mul_of_nonneg_left (le_weight ξ) (by positivity)

/-- The general order estimate requires the moment of order 1+s. -/
theorem order_multiplier (hk : Measurable k) (hp : ∀ r, 0 ≤ r → 0 ≤ k r)
    (he : ‖e‖ = 1) {s : ℝ} (hs : 0 ≤ s) (hs' : s ≤ 1)
    (hm : Integrable (moment (E := E) k s)) :
    Bound ((∫ z : E, moment k s z) * (2 * π) ^ s) (multiplier s (cycles k e)) := by
  have hM : 0 ≤ ∫ z : E, moment k s z :=
    integral_nonneg fun z => mul_nonneg (hp _ (norm_nonneg z))
      (Real.rpow_nonneg (norm_nonneg _) _)
  refine multiplier_bound (measurable_cycles hk e) (by positivity) fun ξ => ?_
  rw [mul_assoc, ← Real.mul_rpow (by positivity : 0 ≤ 2 * π) (weight_pos ξ).le]
  exact (order_bound hp he hs hs' hm _).trans
    (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (norm_nonneg _) (frequency_le ξ) hs) hM)

theorem nonlocal_bound (hk : Profile E k) (he : ‖e‖ = 1) :
    Bound (finrank ℝ E * (2 * π)) (multiplier 1 (cycles k e)) := by
  refine multiplier_bound (measurable_cycles hk.measurable e) (by positivity) fun ξ => ?_
  rw [Real.rpow_one, mul_assoc, mul_comm (finrank ℝ E : ℝ)]
  exact (bound hk he _).trans (mul_le_mul_of_nonneg_right (frequency_le ξ) (by positivity))

omit [FiniteDimensional ℝ E] in
theorem local_bound (he : ‖e‖ = 1) :
    Bound (2 * π) (multiplier 1 (localCycles e)) := by
  refine multiplier_bound (by unfold localCycles; fun_prop) (by positivity) fun ξ => ?_
  rw [Real.rpow_one]
  exact (abs_real_inner_le_norm e _).trans (by rw [he, one_mul]; exact frequency_le ξ)

/-- Directional derivative in the normalized profile. -/
def component (k : ℝ → ℝ) (e : E) : Data E →L[ℂ] Data E :=
  op volume (finrank ℝ E * (2 * π)) (multiplier 1 (cycles k e))

/-- Local directional derivative, with the same order shift. -/
def localComponent (e : E) : Data E →L[ℂ] Data E :=
  op volume (2 * π) (multiplier 1 (localCycles e))

theorem multiplier_limit (h : Shrinking E K) (he : ‖e‖ = 1) (ξ : E) :
    Tendsto (fun δ => multiplier 1 (cycles (K δ) e) ξ)
      (𝓝[>] 0) (𝓝 (multiplier 1 (localCycles e) ξ)) := by
  unfold multiplier
  exact (Complex.continuous_ofReal.continuousAt.tendsto.comp
    ((limit h he ((2 * π) • ξ)).div_const _)).const_mul _

theorem moving_limit (h : Shrinking E K) (he : ‖e‖ = 1)
    {v : ℝ → Data E} {u : Data E} (hv : Tendsto v (𝓝[>] 0) (𝓝 u)) :
    Tendsto (fun δ => component (K δ) e (v δ)) (𝓝[>] 0) (𝓝 (localComponent e u)) :=
  moving (h.mono fun _ hp => nonlocal_bound hp.1 he) (local_bound he)
    (multiplier_limit h he) hv

/-- Imaginary symbols give the negative adjoint on the chart L² space. -/
theorem skew (hk : Profile E k) (he : ‖e‖ = 1) (u v : Data E) :
    inner ℂ (component k e u) v = inner ℂ u (-(component k e v)) := by
  have hm := nonlocal_bound hk he
  rw [inner_neg_right, L2.inner_def, L2.inner_def, ← integral_neg]
  apply integral_congr_ae
  unfold component
  filter_upwards [hm.apply_ae u, hm.apply_ae v] with ξ hu hv
  rw [hu, hv, RCLike.inner_apply, RCLike.inner_apply]
  simp only [multiplier, map_mul, Complex.conj_I, Complex.conj_ofReal]
  ring

end NonLocalLib.Kernel.RadialDerivative
