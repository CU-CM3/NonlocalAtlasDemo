module

public import NonLocalLib.Application.P4Flux
import Mathlib.Tactic.Ring

/-!
# P4 — Green identity on the physical body

Use the two endpoint forces from the constitutive law. For nonconstant
coefficients the shear term involves the sum at the two endpoints. No
translation invariance or constant modulus assumption is needed.
-/

@[expose] public section
noncomputable section

namespace NonLocalLib.Application.P4.Body

open MeasureTheory Filter Set
open scoped ENNReal RealInnerProductSpace

variable {s : Set V} {w : V → V → ℝ} {κ η : V → ℝ}

open InnerProductSpace

/-- Integrating the emitted force against the projected difference gives (18). -/
theorem emitted_work (H : Coefficients s w κ η) (hs : s.Nonempty) (u v : Fields s) :
    (∫ z, outward w κ η u z * bondTrace v z ∂(dom s).prod (dom s)) = work18 w κ η u v := by
  have := H.rows.finite
  let f := fun z : V × V => η z.1 * w z.1 z.2 * (bondTrace u z * bondTrace v z)
  let g := fun z : V × V => sigma s w κ η z.1 * meanTrace w u z.1 *
    (omega s w z.1 z.2 * bondTrace v z)
  have split : (fun z => outward w κ η u z * bondTrace v z) = f + g := by
    funext z
    simp only [f,g,Pi.add_apply,outward,scalarFlux,meanTrace]
    ring
  have hf : Integrable f ((dom s).prod (dom s)) := (work_finite H hs u v).1
  have hi := outward_pairing H hs u (bond_meas v) (bond_square H v)
  rw [split] at hi ⊢
  have hg : Integrable g ((dom s).prod (dom s)) := by
    simpa only [add_sub_cancel_left] using hi.sub hf
  rw [integral_add' hf hg,integral_prod _ hg,work18]
  congr 1
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem (μ:=volume) H.rows.opened.measurableSet] with x hx
  dsimp only [g]
  rw [integral_const_mul,← (trace_integral H v hx).2,mul_assoc]

/-- The force on a bond before integrating in the second endpoint. -/
def pairedReading (w : V → V → ℝ) (κ η : V → ℝ) (u v : Fields s) (z : V × V) :=
  (outward w κ η u z + outward w κ η u z.swap) * endpointReading v z

theorem exchanged_work (H : Coefficients s w κ η) (hs : s.Nonempty) (u v : Fields s) :
    Integrable (pairedReading w κ η u v) ((dom s).prod (dom s)) ∧
    (∫ z, pairedReading w κ η u v z ∂(dom s).prod (dom s)) = work18 w κ η u v := by
  have := H.rows.finite
  let f := fun z : V × V => outward w κ η u z * endpointReading v z
  let g := fun z : V × V => outward w κ η u z * bondTrace v z
  have hf : Integrable f ((dom s).prod (dom s)) :=
    outward_pairing H hs u (endpoint_meas v) (reading_square H v)
  have hg : Integrable g ((dom s).prod (dom s)) :=
    outward_pairing H hs u (bond_meas v) (bond_square H v)
  have split : pairedReading w κ η u v = f + fun z => (g - f) z.swap := by
    funext z
    rcases z with ⟨x,y⟩
    simp only [pairedReading,Pi.add_apply,Pi.sub_apply,Prod.swap_prod_mk,f,g,
      bond_inner,inner_sub_right,endpointReading,direction_rev x y,inner_neg_left]
    ring
  rw [split]
  refine ⟨hf.add (hg.sub hf).swap,?_⟩
  have hi : Integrable (fun z : V × V => (g - f) z.swap) ((dom s).prod (dom s)) :=
    (hg.sub hf).swap
  rw [integral_add' hf hi,integral_prod_swap,integral_sub' hg hf,add_sub_cancel]
  exact emitted_work H hs u v

theorem paired_vector (H : Coefficients s w κ η) {x y : V} (hx : x ∈ s) (hy : y ∈ s)
    (u : Fields s) :
    shearAction w η u x y + pressureAction s w κ η u x y =
      (outward w κ η u (x,y) + outward w κ η u (y,x)) • direction x y := by
  have he : bondTrace u (y,x) = bondTrace u (x,y) := by
    simp only [bondTrace,adjoint_rev u x y]
  rw [shearAction,shear_flux_action H hx hy,WithLp.toLp_ofLp,phiOne,op_scale,
    rankOne_apply,smul_smul,pressureAction,← add_smul]
  simp only [outward,he,H.symmetric x hx y hy,Endpoints.other,bond_inner]
  congr 1
  ring

theorem paired_row (H : Coefficients s w κ η) {x : V} (hx : x ∈ s) (u v : Fields s) :
    ⟪negativeL s w κ η u x,v x⟫ = ∫ y, pairedReading w κ η u v (x,y) ∂dom s := by
  obtain ⟨ha,hb,_⟩ := paired_decomposition H (Lp.memLp u) hx
  rw [negativeL,← integral_add' ha hb,real_inner_comm,← integral_inner (𝕜:=ℝ) (ha.add hb)]
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem (μ:=volume) H.rows.opened.measurableSet] with y hy
  rw [Pi.add_apply,paired_vector H hx hy,real_inner_smul_right,real_inner_comm]
  rfl

/-- The physical integral operator and the virtual work form agree on all L² tests. -/
theorem green_identity (H : Coefficients s w κ η) (hs : s.Nonempty) (u v : Fields s) :
    testable s (negativeL s w κ η u) v ∧
    loadOn s (negativeL s w κ η u) v = work18 w κ η u v := by
  have := H.rows.finite
  obtain ⟨hi,he⟩ := exchanged_work H hs u v
  have eq : (fun x => ⟪negativeL s w κ η u x,v x⟫) =ᵐ[dom s]
      (fun x => ∫ y, pairedReading w κ η u v (x,y) ∂dom s) := by
    filter_upwards [ae_restrict_mem (μ:=volume) H.rows.opened.measurableSet] with x hx
    exact paired_row H hx u v
  refine ⟨hi.integral_prod_left.congr eq.symm,?_⟩
  rw [loadOn,integral_congr_ae eq,← integral_prod _ hi,he]

#print axioms exchanged_work
#print axioms paired_vector
#print axioms green_identity

end NonLocalLib.Application.P4.Body
