module

public import NonLocalLib.Application.P4Korn
public import NonLocalLib.Kernel.MixedWork

/-!
# P4 · Polarization of the two physical readings in (18)

Both traces are defined on L² equivalence classes. Pointwise choices
of representatives disappear in the two relevant measures. In
particular the coefficient of the integrated trace can be signed.
-/

@[expose] public section
noncomputable section

namespace NonLocalLib.Application.P4.Body

open MeasureTheory Filter Set
open scoped ENNReal RealInnerProductSpace

variable {s : Set V} {w : V → V → ℝ} {κ η : V → ℝ}

/-- Trace of the two-point adjoint (7b). -/
def bondTrace (u : Fields s) (z : V × V) := (adjoint u z.1 z.2).trace

/-- Trace of the integrated adjoint (8b). -/
def meanTrace (w : V → V → ℝ) (u : Fields s) (x : V) := (meanTensor s w u x).trace

theorem bond_add_ae (u v : Fields s) :
    ∀ᵐ z ∂(dom s).prod (dom s), bondTrace (u + v) z = bondTrace u z + bondTrace v z := by
  have h := Lp.coeFn_add u v
  filter_upwards [(Measure.quasiMeasurePreserving_fst (ν:=dom s)).ae h,
    (Measure.quasiMeasurePreserving_snd (μ:=dom s)).ae h] with z hx hy
  simp only [bondTrace, adjoint_trace, projected, hx, hy, Pi.add_apply]
  rw [add_sub_add_comm, inner_add_left]

theorem bond_scale_ae (t : ℝ) (u : Fields s) :
    ∀ᵐ z ∂(dom s).prod (dom s), bondTrace (t • u) z = t * bondTrace u z := by
  have h := Lp.coeFn_smul t u
  filter_upwards [(Measure.quasiMeasurePreserving_fst (ν:=dom s)).ae h,
    (Measure.quasiMeasurePreserving_snd (μ:=dom s)).ae h] with z hx hy
  simp only [bondTrace, adjoint_trace, projected, hx, hy, Pi.smul_apply]
  rw [← smul_sub, real_inner_smul_left]

/-- The trace can be taken under the integral, including the actual
normalizer. Finiteness follows from that of the nine tensor entries. -/
theorem trace_integral (H : Coefficients s w κ η) (u : Fields s) {x : V} (hx : x ∈ s) :
    Integrable (fun y => omega s w x y * bondTrace u (x,y)) (dom s) ∧
    meanTrace w u x = ∫ y in s, omega s w x y * bondTrace u (x,y) := by
  have hi := fun i (_ : i ∈ (Finset.univ : Finset (Fin 3))) =>
    entry_integrable H.rows (Lp.memLp u) hx i i
  simp only [meanTrace, meanTensor, bondTrace, Matrix.trace, Matrix.diag_apply,
    Matrix.of_apply, Finset.mul_sum]
  exact ⟨integrable_finsetSum _ hi, (integral_finsetSum _ hi).symm⟩

theorem mean_add_ae (H : Coefficients s w κ η) (u v : Fields s) :
    ∀ᵐ x ∂dom s, meanTrace w (u + v) x = meanTrace w u x + meanTrace w v x := by
  have := H.rows.finite
  filter_upwards [ae_restrict_mem (μ:=volume) H.rows.opened.measurableSet,
    Measure.ae_ae_of_ae_prod (bond_add_ae u v)] with x hx h
  rw [(trace_integral H (u + v) hx).2, (trace_integral H u hx).2,
    (trace_integral H v hx).2, ← integral_add (trace_integral H u hx).1
      (trace_integral H v hx).1]
  apply integral_congr_ae
  filter_upwards [h] with y hy
  rw [hy, mul_add]

theorem mean_scale_ae (H : Coefficients s w κ η) (t : ℝ) (u : Fields s) :
    ∀ᵐ x ∂dom s, meanTrace w (t • u) x = t * meanTrace w u x := by
  have := H.rows.finite
  filter_upwards [ae_restrict_mem (μ:=volume) H.rows.opened.measurableSet,
    Measure.ae_ae_of_ae_prod (bond_scale_ae t u)] with x hx h
  rw [(trace_integral H (t • u) hx).2, (trace_integral H u hx).2, ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [h] with y hy
  rw [hy, mul_left_comm]

theorem pair_readings (H : Coefficients s w κ η) :
    Kernel.MixedWork.Readings ((dom s).prod (dom s)) (fun z => η z.1 * w z.1 z.2)
      (bondTrace (s:=s)) := by
  refine ⟨bond_add_ae, bond_scale_ae, fun u => ?_⟩
  simp only [bondTrace, mul_assoc]
  exact pair_integrable H (Lp.memLp u)

theorem local_readings (H : Coefficients s w κ η) (hs : s.Nonempty) :
    Kernel.MixedWork.Readings (dom s) (sigma s w κ η) (meanTrace (s:=s) w) :=
  ⟨mean_add_ae H, mean_scale_ae H, fun u =>
    ((physical_iff H hs _).mpr (Lp.memLp u)).localPart⟩

#print axioms trace_integral
#print axioms pair_readings
#print axioms local_readings

end NonLocalLib.Application.P4.Body
