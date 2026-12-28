module

public import NonLocalLib.Application.H3FifthCosine

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# H3 · The mixture has nonintegrable modulus along each nonzero scaling ray
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.H3Fifth

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ENNReal
variable {Ω W I : Type*} [MeasurableSpace Ω] [MeasurableSpace W]
    {P : Measure Ω} {Q : Measure W} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    {β c t s r x u v δ ε : ℝ}
open Real
namespace Orbit
variable {z : ℂ} {g d : ℝ → ℝ} {a b h L R p : ℝ}


/-- The ordinary density and the lower tail condition used in (4.10). -/
structure Tail (g : ℝ → ℝ) (β : ℝ) : Prop where
  measurable : Measurable g
  nonneg : ∀ x > 0, 0 ≤ g x
  integrable : Integrable g positive
  tail : ∃ a L : ℝ, 0 < a ∧ 0 < L ∧ ∀ x ≥ L, a*x^(-β-1) ≤ g x

theorem log_lower (hg : Tail g β) (hz : 0 < z.re) (ha : 0 < a) (ht : 0 < t) (hβ : 0 < β)
    (hL : 0 < L) (hR : L ≤ R) (hb : ∀ x ≥ L, a*x^(-β-1) ≤ g x)
    (hφ : Integrable (characteristic g (clock t β) z) positive) :
    gain z a t β * Real.log (R/L) ≤
      ∫ r in Ioi (0:ℝ), ‖characteristic g (clock t β) z r‖ := by
  have hr := hL.trans_le hR
  have hm : Measurable (clock t β) := by unfold clock; fun_prop
  obtain ⟨hi,hh⟩ := damped_bound hg.integrable hg.measurable hm
    (fun _ hx => (clock_pos ht hx β).le) hz.le (clock_pos ht hr β) hφ
  have hs : Ioc L R ⊆ Ioi (0:ℝ) := fun _ hx => hL.trans hx.1
  have hp : 0 ≤ᵐ[positive] lower g (clock t β) z (clock t β R) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    exact lower_nonneg hz (hg.nonneg _ hx) (clock_pos ht hr β) (clock_pos ht hx β).le
  have hq : IntegrableOn (fun x : ℝ => gain z a t β * x⁻¹) (Ioc L R) := by
    have hc : ContinuousOn (fun x : ℝ => gain z a t β * x⁻¹) (Icc L R) :=
      continuousOn_const.mul (continuousOn_id.inv₀ (fun _ hx => (hL.trans_le hx.1).ne'))
    exact hc.integrableOn_Icc.mono_set Ioc_subset_Icc_self
  rw [← integral_inv_of_pos hL hr,← intervalIntegral.integral_const_mul,
    intervalIntegral.integral_of_le hR]
  apply le_trans _ hh
  have hi' : IntegrableOn (lower g (clock t β) z (clock t β R)) (Ioi 0) := hi
  refine le_trans ?_ (setIntegral_mono_set hi' hp (Eventually.of_forall (fun _ hx => hs hx)))
  apply integral_mono_ae hq (hi'.mono_set hs)
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
  exact inverse_tail hz ha ht hβ (hL.trans hx.1) hx.2 (hb x hx.1.le)

-- claim: H3-t4-3@1
/-- Journal pp. 633–634, (4.9) and (4.10). A replacement for the
pointwise real-part estimate. For a complex exponent with positive
real part, averaging the characteristic integral over the dilation
parameter gives a logarithmic lower bound. Thus its modulus cannot
be integrable along that ray. -/
theorem orbit_not_integrable (hg : Tail g β) (hz : 0 < z.re) (ht : 0 < t) (hβ : 0 < β) :
    ¬ Integrable (characteristic g (clock t β) z) positive := by
  intro hφ
  obtain ⟨a,L,ha,hL,hb⟩ := hg.tail
  let M := ∫ r in Ioi (0:ℝ), ‖characteristic g (clock t β) z r‖
  have hp := gain_pos hz ha ht β
  have hu := Real.tendsto_log_atTop.eventually (eventually_gt_atTop (M / gain z a t β + Real.log L))
  obtain ⟨R,hR,h'⟩ := ((eventually_ge_atTop L).and hu).exists
  have hi := log_lower hg hz ha ht hβ hL hR hb hφ
  rw [Real.log_div (hL.trans_le hR).ne' hL.ne'] at hi
  have hl : M / gain z a t β < Real.log R - Real.log L := by linarith
  exact ((div_lt_iff₀ hp).mp hl).not_ge ((mul_comm _ _).trans_le hi)

#print axioms orbit_not_integrable

end Orbit

end NonLocalLib.Application.H3Fifth
