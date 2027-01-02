module

public import NonLocalLib.Application.P4Pressure
import Mathlib.Tactic.Ring

/-!
# P4 — integrate the one-ended force against both test readings

Control the projection of a single displacement and the projection of its
difference separately, so the change of variables in the Green identity
never splits a conditionally convergent integral.
-/

@[expose] public section
noncomputable section

namespace NonLocalLib.Application.P4.Body

open MeasureTheory Filter Set
open scoped ENNReal RealInnerProductSpace

variable {s : Set V} {w : V → V → ℝ} {κ η : V → ℝ}

/-- Contribution emitted at the first endpoint of an ordered bond. -/
def outward (w : V → V → ℝ) (κ η : V → ℝ) (u : Fields s) (z : V × V) :=
  η z.1 * w z.1 z.2 * bondTrace u z + scalarFlux s w κ η u z.1 z.2

def endpointReading (v : Fields s) (z : V × V) := ⟪direction z.1 z.2, v z.1⟫

theorem bond_inner (u : Fields s) (x y : V) :
    bondTrace u (x,y) = ⟪direction x y,u x - u y⟫ := by
  simp only [bondTrace,adjoint_trace,projected,direction]
  rw [← neg_sub x y,← neg_sub (u x) (u y),smul_neg,inner_neg_left,inner_neg_right,
    neg_neg,real_inner_comm]

theorem bond_square (H : Coefficients s w κ η) (u : Fields s) :
    Integrable (fun z : V × V => w z.1 z.2 * bondTrace u z ^ 2)
      ((dom s).prod (dom s)) := by
  simp only [bondTrace,adjoint_trace]
  exact unweighted_jump H (Lp.memLp u)

theorem bond_meas [SFinite (dom s)] (u : Fields s) :
    AEStronglyMeasurable (bondTrace u) ((dom s).prod (dom s)) := by
  unfold bondTrace
  simp only [adjoint_trace]
  exact projected_meas (Lp.memLp u).aestronglyMeasurable

theorem endpoint_meas [SFinite (dom s)] (v : Fields s) :
    AEStronglyMeasurable (endpointReading v) ((dom s).prod (dom s)) := by
  have hd : Measurable (fun z : V × V => direction z.1 z.2) :=
    (measurable_fst.dist measurable_snd).inv.smul (measurable_fst.sub measurable_snd)
  exact hd.aestronglyMeasurable.inner (Lp.memLp v).aestronglyMeasurable.comp_fst

theorem reading_square (H : Coefficients s w κ η) (v : Fields s) :
    Integrable (fun z : V × V => w z.1 z.2 * endpointReading v z ^ 2)
      ((dom s).prod (dom s)) := by
  have := H.rows.finite
  refine (weighted_endpoint H (Lp.memLp v).norm).mono_nonneg
    (H.weight.mul ((endpoint_meas v).aemeasurable.pow_const 2).aestronglyMeasurable) ?_ ?_
  · filter_upwards [cut_ae (w:=w) H.rows.opened.measurableSet] with z he
    exact mul_nonneg (he ▸ H.extend.nn z.1 z.2) (sq_nonneg _)
  filter_upwards [cut_ae (w:=w) H.rows.opened.measurableSet] with z he
  apply mul_le_mul_of_nonneg_left _ (show 0 ≤ w z.1 z.2 by rw [← he]; exact H.extend.nn _ _)
  rw [← sq_abs (endpointReading v z)]
  apply pow_le_pow_left₀ (abs_nonneg _) _ 2
  exact (abs_real_inner_le_norm _ _).trans
    (mul_le_of_le_one_left (norm_nonneg _) (direction_norm _ _))

theorem outward_pairing (H : Coefficients s w κ η) (hs : s.Nonempty) (u : Fields s)
    {q : V × V → ℝ} (hq : AEStronglyMeasurable q ((dom s).prod (dom s)))
    (iq : Integrable (fun z : V × V => w z.1 z.2 * q z ^ 2) ((dom s).prod (dom s))) :
    Integrable (fun z : V × V => outward w κ η u z * q z) ((dom s).prod (dom s)) := by
  have := H.rows.finite
  have hm := ae_restrict_mem (μ:=volume) H.rows.opened.measurableSet
  have hx := (Measure.quasiMeasurePreserving_fst (ν:=dom s)).ae hm
  have hy := (Measure.quasiMeasurePreserving_snd (μ:=dom s)).ae hm
  have hj := weighted_mixed H (bond_meas u) hq (bond_square H u) iq
  have ha := hj.bdd_mul (c:=H.a₁) H.ea.comp_fst (by
    filter_upwards [hx] with z hz
    rw [Real.norm_eq_abs,abs_of_nonneg (H.ap.le.trans (H.shear _ hz).1)]
    exact (H.shear _ hz).2)
  have hp := pressure_square H hs u
  have hv := weighted_mixed H hp.aestronglyMeasurable.comp_fst hq (weighted_endpoint H hp) iq
  have hd : AEStronglyMeasurable (fun z : V × V => dist z.1 z.2) ((dom s).prod (dom s)) :=
    (measurable_fst.dist measurable_snd).aestronglyMeasurable
  have hb := hv.bdd_mul (c:=Metric.diam s) hd (by
    filter_upwards [hx,hy] with z h₁ h₂
    rw [Real.norm_of_nonneg dist_nonneg]
    exact Metric.dist_le_diam_of_mem H.rows.bounded h₁ h₂)
  refine (ha.add hb).congr ?_
  filter_upwards [hx] with z hz
  rw [Pi.add_apply,outward,flux_pressure H u hz]
  ring

#print axioms pressure_square
#print axioms outward_pairing

end NonLocalLib.Application.P4.Body
