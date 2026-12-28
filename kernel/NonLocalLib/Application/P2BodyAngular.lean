module

public import NonLocalLib.Application.P2BodyTorque
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# P2 · Propositions 8.1 and 8.2 on a bounded body

Silling et al., J. Elasticity 88 (2007), pp. 160–164. The balance to
be proved is exactly the volume integral (34). It is imposed at every
time. Time differentiation of an integral is not used in (34).
-/

@[expose] public section
noncomputable section

namespace NonLocalLib.Application.P2.Body
open MeasureTheory Filter Topology Set NonLocalLib.Kernel.EdgeKernel Function
open NonLocalLib.Kernel.Interaction Metric
open scoped RealInnerProductSpace

variable {B : Set Vec3} {δ : ℝ} {μ : Measure Vec3} {F : Vec3 → Vec3 → Vec3}
    {Y a b v : Vec3 → Vec3} {ρ : Vec3 → ℝ}

def localMoment (μ : Measure Vec3) (δ : ℝ) (F : Vec3 → Vec3 → Vec3)
    (Y : Vec3 → Vec3) :=
  ∀ᵐ x ∂μ, (∫ y in ball x δ, crossLeft (Y y - Y x) (F x y) ∂μ) = 0

def ordinary (μ : Measure Vec3) (δ : ℝ) (F : Vec3 → Vec3 → Vec3)
    (Y : Vec3 → Vec3) :=
  ∀ᵐ x ∂μ, ∀ᵐ y ∂μ.restrict (ball x δ),
    ∃ t : ℝ, F x y = t • (‖Y y - Y x‖⁻¹ • (Y y - Y x))

theorem ordinary.cancels (h : ordinary μ δ F Y) : localMoment μ δ F Y := by
  filter_upwards [h] with x hx
  apply integral_eq_zero_of_ae
  filter_upwards [hx] with y hy
  obtain ⟨t,ht⟩ := hy
  rw [ht,map_smul,map_smul,crossLeft_self,smul_zero,smul_zero]
  rfl

theorem extended_moment (h : localMoment μ δ F Y) :
    localMoment μ δ (localize δ F) Y := by
  filter_upwards [h] with x hx
  refine Eq.trans ?_ hx
  apply setIntegral_congr_fun measurableSet_ball
  intro y hy
  dsimp only
  rw [localize,ite_eq_left hy]

-- claim: P2-result-3@1
/-- The local zero-moment condition (41) implies (34) for any motion
with the constitutive force (39). In particular (44) implies (41).
Use volume on the bounded body, the actual spherical neighborhoods,
and local square-integrability from the state inner product (11).
Both torque pairings and the force exchange are proved integrable. -/
theorem angular_balance (hb : Bornology.IsBounded B) (hr : 0 < δ)
    (hy : ∀ x ∈ B, MemLp (fun z => Y z - Y x) 2 ((volumeOn B).restrict (ball x δ)))
    (hf : BoundedState (volumeOn B) δ F)
    (hm : Motion (volumeOn B) (fun x => ball x δ) (localize δ F) ρ a b) :
    (ordinary (volumeOn B) δ F Y → localMoment (volumeOn B) δ F Y) ∧
    (localMoment (volumeOn B) δ F Y →
      (∫ x, crossLeft (Y x) (ρ x • a x - b x) ∂volumeOn B) = 0) := by
  let := volume_finite hb
  refine ⟨ordinary.cancels,fun h => ?_⟩
  have hi := global_position hb hr hy
  obtain ⟨hiF,C,hC⟩ := hf.extension
  apply angularMomentum hm (symmetry δ) (supported δ F) (diff_integrable hiF)
  · exact weighted_cross (hi.comp_fst _) hiF.aestronglyMeasurable hC
  · exact weighted_cross (hi.comp_snd _) hiF.aestronglyMeasurable hC
  · exact Or.inl (extended_moment h)

#print axioms angular_balance

end NonLocalLib.Application.P2.Body
