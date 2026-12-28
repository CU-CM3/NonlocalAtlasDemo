module

public import NonLocalLib.Application.P2BodyHorizon
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# P2 · The printed force balance and differentiation of total momentum

Equation (31) integrates the local acceleration. The derivative of
the integral of velocity is a separate assertion. The latter is
proved when the accelerations have a local integrable majorant.
-/

@[expose] public section
noncomputable section

namespace NonLocalLib.Application.P2.Body
open MeasureTheory Filter Topology Set NonLocalLib.Kernel.EdgeKernel Function
open NonLocalLib.Kernel.Interaction Metric
open scoped RealInnerProductSpace

variable {B : Set Vec3} {δ : ℝ} {μ : Measure Vec3} {F : Vec3 → Vec3 → Vec3}
    {Y a b v : Vec3 → Vec3} {ρ : Vec3 → ℝ}

theorem formula31 (hb : Bornology.IsBounded B)
    (hf : IntegrableOn (uncurry F) (incident δ) ((volumeOn B).prod (volumeOn B)))
    (he : Integrable b (volumeOn B))
    (hm : Motion (volumeOn B) (fun x => ball x δ) (localize δ F) ρ a b) :
    (∫ x, ρ x • a x ∂volumeOn B) = ∫ x, b x ∂volumeOn B := by
  let := volume_finite hb
  exact linearMomentum hm (symmetry δ) (supported δ F)
    (diff_integrable (local_integrable hf)) he

-- claim: P2-result-2@1
/-- Proposition 7.1, pp. 160–161. The first conclusion is exactly (31)
for integrable incident and external forces. The second explains when
this integral is the derivative of total momentum. Spatial integrability
at one time alone is not used to differentiate an integral in time. -/
theorem linear_rate (hb : Bornology.IsBounded B)
    (hf : IntegrableOn (uncurry F) (incident δ) ((volumeOn B).prod (volumeOn B)))
    (he : Integrable b (volumeOn B)) {t : ℝ} {A V : ℝ → Vec3 → Vec3}
    (hm : Motion (volumeOn B) (fun x => ball x δ) (localize δ F) ρ (A t) b) :
    (∫ x, ρ x • A t x ∂volumeOn B) = (∫ x, b x ∂volumeOn B) ∧
    ∀ s ∈ 𝓝 t, ∀ G : Vec3 → ℝ, Integrable G (volumeOn B) →
      (∀ᶠ u in 𝓝 t, AEStronglyMeasurable (fun x => ρ x • V u x) (volumeOn B)) →
      Integrable (fun x => ρ x • V t x) (volumeOn B) →
      (∀ᵐ x ∂volumeOn B, ∀ u ∈ s, ‖ρ x • A u x‖ ≤ G x) →
      (∀ᵐ x ∂volumeOn B, ∀ u ∈ s, HasDerivAt (fun r => V r x) (A u x) u) →
      HasDerivAt (fun r => ∫ x, ρ x • V r x ∂volumeOn B)
        (∫ x, b x ∂volumeOn B) t := by
  let := volume_finite hb
  have eq := formula31 hb hf he hm
  refine ⟨eq,?_⟩
  intro s hs G hi hV hv hl hd
  have ha : Integrable (fun x => ρ x • A t x) (volumeOn B) := by
    have hu := (diff_integrable (local_integrable hf)).integral_prod_left
    apply (hu.add he).congr
    filter_upwards [hm.ambient (symmetry δ) (supported δ F)] with x hx
    exact hx.symm
  rw [← eq]
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F' := fun u x => ρ x • A u x) hs hV hv ha.aestronglyMeasurable hl hi ?_).2
  filter_upwards [hd] with x hx
  exact fun u hu => (hx u hu).const_smul (ρ x)

#print axioms linear_rate

end NonLocalLib.Application.P2.Body
