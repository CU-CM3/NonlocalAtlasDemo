module

public import NonLocalLib.Application.P4Traction
public import NonLocalLib.Application.P4MatrixDecomposition
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-!
# P4 — control of the signed volumetric force

The coefficient σ need not be positive. Its normalized value τ is bounded and
the square of the pressure is τ times the signed local term of (18). This
avoids assuming a bounded displacement or taking a square root of σ.
-/

@[expose] public section
noncomputable section

namespace NonLocalLib.Application.P4.Body

open MeasureTheory Filter Set
open scoped ENNReal RealInnerProductSpace

variable {s : Set V} {w : V → V → ℝ} {κ η : V → ℝ}

/-- The pressure is square integrable even when the second term changes sign. -/
theorem pressure_square (H : Coefficients s w κ η) (hs : s.Nonempty) (u : Fields s) :
    MemLp (pressure s w κ η u) 2 (dom s) := by
  have := H.rows.finite
  have hd : AEStronglyMeasurable (fun z : V × V => dist z.1 z.2) ((dom s).prod (dom s)) :=
    (measurable_fst.dist measurable_snd).aestronglyMeasurable
  have hm : AEStronglyMeasurable (pressure s w κ η u) (dom s) :=
    H.tau_meas.mul
      (H.weight.mul ((projected_meas (Lp.memLp u).aestronglyMeasurable).mul hd)).integral_prod_right'
  apply (memLp_two_iff_integrable_sq hm).mpr
  obtain ⟨T,_,ht⟩ := H.tau_bound
  have hi := ((physical_iff H hs _).mpr (Lp.memLp u)).localPart
  have hb := hi.bdd_mul (c:=T) H.tau_meas (by
    filter_upwards [ae_restrict_mem (μ:=volume) H.rows.opened.measurableSet] with x hx
    rw [Real.norm_eq_abs]
    exact ht x hx)
  refine hb.congr ?_
  filter_upwards [ae_restrict_mem (μ:=volume) H.rows.opened.measurableSet] with x hx
  rw [localTerm,tensor_trace H.rows (Lp.memLp u) hx,pressure,trace,tau]
  simp only [dom,div_eq_mul_inv]
  ring

theorem weighted_endpoint (H : Coefficients s w κ η) {p : V → ℝ}
    (hp : MemLp p 2 (dom s)) :
    Integrable (fun z : V × V => w z.1 z.2 * (p z.1) ^ 2) ((dom s).prod (dom s)) := by
  have := H.rows.finite
  have hi := (memLp_two_iff_integrable_sq hp.aestronglyMeasurable).mp hp
  have hm := H.weight.mul hi.aestronglyMeasurable.comp_fst
  refine (integrable_prod_iff hm).mpr ⟨?_,?_⟩
  · filter_upwards [ae_restrict_mem (μ:=volume) H.rows.opened.measurableSet] with x hx
    exact ((H.rows.square x hx).integrable (by norm_num)).mul_const (p x ^ 2)
  refine (hi.const_mul (rowCap s H.M)).mono_nonneg hm.norm.integral_prod_right'
    (ae_of_all _ fun x => integral_nonneg fun y => norm_nonneg _) ?_
  filter_upwards [ae_restrict_mem (μ:=volume) H.rows.opened.measurableSet] with x hx
  calc
    _ = ∫ y in s, w x y * (p x) ^ 2 := by
      apply integral_congr_ae
      filter_upwards [ae_restrict_mem (μ:=volume) H.rows.opened.measurableSet] with y hy
      exact Real.norm_of_nonneg (mul_nonneg (H.rows.nn x hx y hy) (sq_nonneg _))
    _ ≤ _ := by
      rw [integral_mul_const]
      exact mul_le_mul_of_nonneg_right (H.rows.mass hx) (sq_nonneg _)

/-- Weighted Young inequality on the product of two copies of the body. -/
theorem weighted_mixed (H : Coefficients s w κ η) {p q : V × V → ℝ}
    (hp : AEStronglyMeasurable p ((dom s).prod (dom s)))
    (hq : AEStronglyMeasurable q ((dom s).prod (dom s)))
    (ip : Integrable (fun z : V × V => w z.1 z.2 * p z ^ 2) ((dom s).prod (dom s)))
    (iq : Integrable (fun z : V × V => w z.1 z.2 * q z ^ 2) ((dom s).prod (dom s))) :
    Integrable (fun z : V × V => w z.1 z.2 * (p z * q z)) ((dom s).prod (dom s)) := by
  have := H.rows.finite
  refine (ip.add iq).mono' (H.weight.mul (hp.mul hq)) ?_
  have hm := ae_restrict_mem (μ:=volume) H.rows.opened.measurableSet
  filter_upwards [(Measure.quasiMeasurePreserving_fst (ν:=dom s)).ae hm,
    (Measure.quasiMeasurePreserving_snd (μ:=dom s)).ae hm] with z hx hy
  have hw := H.rows.nn _ hx _ hy
  rw [Real.norm_eq_abs, abs_mul,abs_of_nonneg hw,abs_mul,Pi.add_apply,← mul_add]
  apply mul_le_mul_of_nonneg_left _ hw
  nlinarith [sq_nonneg (|p z| - |q z|),sq_abs (p z),sq_abs (q z)]

theorem flux_pressure (H : Coefficients s w κ η) (u : Fields s) {x : V} (hx : x ∈ s)
    (y : V) : scalarFlux s w κ η u x y = w x y * (pressure s w κ η u x * dist x y) := by
  rw [scalarFlux,omega,tensor_trace H.rows (Lp.memLp u) hx,trace,pressure,tau]
  simp only [dom,div_eq_mul_inv]
  ring

end NonLocalLib.Application.P4.Body
