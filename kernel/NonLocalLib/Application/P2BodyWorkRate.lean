module

public import NonLocalLib.Application.P2BodyPower
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# P2 · Space and time integration of elastic power

Integrate a pointwise derivative first. No derivative of a spatial
integral and no separate bound on the gradients of the stored energy
are assumed.
-/

@[expose] public section
noncomputable section

namespace NonLocalLib.Application.P2.Body
open MeasureTheory Filter Topology Set NonLocalLib.Kernel.EdgeKernel Function
open NonLocalLib.Kernel.Interaction Metric
open scoped RealInnerProductSpace

variable {B : Set Vec3} {δ : ℝ} {μ : Measure Vec3} {F : Vec3 → Vec3 → Vec3}
    {Y a b v : Vec3 → Vec3} {ρ : Vec3 → ℝ}

variable [IsFiniteMeasure μ]

theorem integrate_power {t : ℝ} {e r : ℝ → Vec3 → ℝ} (ht : 0 ≤ t)
    (e₀ : Integrable (e 0) μ) (et : Integrable (e t) μ)
    (hi : Integrable (uncurry r) ((volume.restrict (Ioc 0 t)).prod μ))
    (hd : ∀ᵐ x ∂μ, ∀ s ∈ Icc 0 t, HasDerivAt (fun q => e q x) (r s x) s) :
    (∫ s in (0:ℝ)..t, ∫ x, r s x ∂μ) = (∫ x, e t x ∂μ) - ∫ x, e 0 x ∂μ := by
  rw [intervalIntegral.integral_of_le ht, integral_integral_swap hi, ← integral_sub et e₀]
  apply integral_congr_ae
  filter_upwards [hd,hi.prod_left_ae] with x hx hix
  have ha := (intervalIntegrable_iff_integrableOn_Ioc_of_le ht).mpr
    (show IntegrableOn (fun s => r s x) (Ioc 0 t) volume from hix)
  rw [← intervalIntegral.integral_of_le ht]
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht
    (fun s hs => (hx s hs).continuousAt.continuousWithinAt)
    (fun s hs => hx s (Ioo_subset_Icc_self hs)) ha

theorem potential_pair (V : Field μ) (T : Vec3 → Field μ)
    (hV : ⇑V =ᵐ[μ] v) (hT : ∀ᵐ x ∂μ, ⇑(T x) =ᵐ[μ] F x)
    (hl : Integrable (fun z : Vec3 × Vec3 => ⟪v z.1,F z.1 z.2⟫) (μ.prod μ))
    (hr : Integrable (fun z : Vec3 × Vec3 => ⟪v z.2,F z.1 z.2⟫) (μ.prod μ)) :
    Integrable (fun x => ⟪T x,bond V (v x)⟫) μ ∧
      (∫ x, ⟪T x,bond V (v x)⟫ ∂μ) =
        (∫ z : Vec3 × Vec3, ⟪v z.2 - v z.1,F z.1 z.2⟫ ∂μ.prod μ) := by
  let f := fun z : Vec3 × Vec3 => ⟪v z.2 - v z.1,F z.1 z.2⟫
  have hi : Integrable f (μ.prod μ) := by
    simpa only [f,inner_sub_left,Pi.sub_def] using hr.sub hl
  have he : (fun x => ⟪T x,bond V (v x)⟫) =ᵐ[μ] fun x => ∫ y, f (x,y) ∂μ := by
    filter_upwards [hT] with x ht
    rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [ht,bond_ae V (v x),hV] with y hf hv hy
    rw [hf,hv,hy,real_inner_comm]
  exact ⟨hi.integral_prod_left.congr he.symm,(integral_congr_ae he).trans
    (integral_prod f hi).symm⟩

#print axioms integrate_power
#print axioms potential_pair

end NonLocalLib.Application.P2.Body
