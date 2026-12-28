module

public import NonLocalLib.Application.I6FifthFaceDual
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Implementing the mesh's normalized moments from face integrals
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.I6.Graded.Fifth
open MeasureTheory Filter Topology Set Metric
open scoped ENNReal NNReal RealInnerProductSpace
open H7Continue Reference
variable {d : ℕ}
namespace Sheet
variable (U : Sheet d)

variable {U} {p : Plane d} {h C : ℝ} {K : Reference.Chart d h}
    {D : Dual U p}

namespace Fits
variable (H : Fits D K C)

include H in
theorem average (f : Field d) :
    K.R.avg (fun x => volume.real K.R.cell * U.mass D.ψ x * f.u (K.loc x) +
      ⟪volume.real K.R.cell • U.flux D.ψ x,f.grad (K.loc x)⟫) = U.select D.ψ f := by
  have he := U.cell_select D.cont D.support K.R.compact.measurableSet H.tube H.level f
  rw [Region.avg,smul_eq_mul,← he]
  apply mul_left_cancel₀ K.R.pos.ne'
  rw [mul_inv_cancel_left₀ K.R.pos.ne',← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem K.R.compact.measurableSet] with x hx
  rw [H.loc hx,id_eq,real_inner_smul_left,density]
  ring

def moment : Moment K C p where
  a x := volume.real K.R.cell * U.mass D.ψ x
  b x := volume.real K.R.cell • U.flux D.ψ x
  ca := continuous_const.mul (U.mass_cont D.cont)
  cb := (continuous_const (y := volume.real K.R.cell)).smul (U.flux_cont D.cont)
  ba _ hx := H.value_bound hx
  bb _ hx := H.flux_bound hx
  affine r g := (H.average (planeField r g)).trans (D.affine r g)

theorem eval (f : Field d) : H.moment.eval f = U.select D.ψ f := H.average f

-- claim: I6-t5-3@1
/-- The same physical face gives identical normalized functionals
for the two adjacent cells. Their volumes may be different. -/
theorem matching {K' : Reference.Chart d h} (H' : Fits D.reverse K' C)
    (f : Field d) : H.moment.eval f = H'.moment.eval f := by
  rw [H.eval,H'.eval]
  exact (U.reverse_select D.ψ f).symm

#print axioms moment
#print axioms matching

end Fits

end Sheet

end NonLocalLib.Application.I6.Graded.Fifth
