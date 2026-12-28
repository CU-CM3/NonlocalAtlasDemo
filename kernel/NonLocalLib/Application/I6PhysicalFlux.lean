module

public import NonLocalLib.Application.I6MatrixEntries
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# I6 · Polarization of the physical energy

The continuous matrix acts on vector-valued L². Its mixed form and the bounded nonnegative potential are identified separately.
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.I6.Graded.Fifth

open MeasureTheory Set Filter Topology
open scoped RealInnerProductSpace
open Metric NonLocalLib.Kernel BoxFlux
open H7Continue Reference
open scoped NNReal ContDiff

variable {d N : ℕ} {h C A ρ : ℝ}
    {ι σ : Type*} [Fintype ι] [DecidableEq ι]
    {T : Board d h C N ι σ}
variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    {B : Base (Lp ℝ 2 (baseVol T)) F}

namespace Form
variable (D : Form T B A)

theorem act_mem (u : F) :
    MemLp (fun x => D.diffusion x (D.grad u x)) 2 (baseVol T) := by
  obtain ⟨r,hb⟩ := (compact_body T).exists_bound_of_continuousOn D.smooth
  have hd : AEStronglyMeasurable D.diffusion (baseVol T) :=
    D.smooth.aestronglyMeasurable (compact_body T).measurableSet
  have hc : Continuous (fun x : (Plane d →L[ℝ] Plane d) × Plane d => x.1 x.2) :=
    continuous_fst.clm_apply continuous_snd
  apply (Lp.memLp (D.grad u)).of_le_mul (c:=r)
    (hc.comp_aestronglyMeasurable (hd.prodMk (Lp.aestronglyMeasurable (D.grad u))))
  filter_upwards [ae_restrict_mem (compact_body T).measurableSet] with x hx
  exact ((D.diffusion x).le_opNorm _).trans (mul_le_mul_of_nonneg_right (hb x hx) (norm_nonneg _))

def act (u : F) := (D.act_mem u).toLp _

theorem act_ae (u : F) : ∀ᵐ x ∂baseVol T, D.act u x = D.diffusion x (D.grad u x) :=
  (D.act_mem u).coeFn_toLp

theorem act_plus (u v : F) : D.act (u+v) = D.act u + D.act v := by
  apply Lp.ext
  filter_upwards [D.act_ae (u+v),D.act_ae u,D.act_ae v,
    Lp.coeFn_add (D.grad u) (D.grad v),Lp.coeFn_add (D.act u) (D.act v)] with x h₁ h₂ h₃ h₄ h₅
  rw [h₁,map_add,h₄,h₅,Pi.add_apply,Pi.add_apply,h₂,h₃,map_add]

theorem exact_energy (u : F) : ‖u‖^2 =
    ⟪D.act u,D.grad u⟫ + ⟪D.pot (B.inc u),B.inc u⟫ := by
  rw [D.energy,L2.inner_def,L2.inner_def,← integral_add (L2.integrable_inner _ _) (L2.integrable_inner _ _)]
  apply integral_congr_ae
  filter_upwards [D.act_ae u,D.pot_ae (B.inc u)] with x hv hw
  rw [hv,hw,Real.inner_apply,real_inner_comm]
  ring

namespace Entries
variable {D : Form T B A} (M : D.Entries)
include M

theorem interchange (u v : F) : ⟪D.act u,D.grad v⟫ = ⟪D.act v,D.grad u⟫ := by
  rw [L2.inner_def,L2.inner_def]
  apply integral_congr_ae
  filter_upwards [M.symm,D.act_ae u,D.act_ae v] with x hx hu hv
  rw [hu,hv,hx]

theorem mixed_form (u v : F) : ⟪u,v⟫ =
    ⟪D.act u,D.grad v⟫ + ⟪D.pot (B.inc u),B.inc v⟫ := by
  have h := D.exact_energy (u+v)
  rw [map_add,map_add,D.act_plus,D.pot_add,inner_add_left,inner_add_left] at h
  simp only [inner_add_right] at h
  rw [M.interchange v u,D.pot_symm (B.inc v) (B.inc u),norm_add_sq_real] at h
  linarith only [h,D.exact_energy u,D.exact_energy v]

#print axioms mixed_form

end Entries
end Form

end NonLocalLib.Application.I6.Graded.Fifth
