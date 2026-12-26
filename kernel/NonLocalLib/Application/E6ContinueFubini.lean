module

public import NonLocalLib.Application.E6ContinueSections
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# E6 · Fubini in L¹

Equality of integrals over spatial sets identifies the Bochner time
primitive with the integral of each absolutely continuous trajectory.
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.E6Continue
open MeasureTheory Filter Topology Real Set
open E6Mild E6MildTests E6StepMoment E5Tests
open NonLocalLib.Kernel ImplicitFlow ContractiveExtension
open scoped NNReal ENNReal RealInnerProductSpace


namespace Sections
open TopologicalSpace

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} {a b L : ℝ}
    {q : X × ℝ → ℝ} {U : ℝ → Lp ℝ 1 μ}

theorem test (μ : Measure X) (s : Set X) :
    ∃ T : Lp ℝ 1 μ →L[ℝ] ℝ, ∀ v, T v = ∫ x in s, v x ∂μ := by
  let P : Lp ℝ 1 μ →ₗ[ℝ] ℝ :=
    { toFun := fun v => ∫ x in s, v x ∂μ
      map_add' := fun u v => by
        rw [← integral_add (L1.integrable_coeFn u).integrableOn
          (L1.integrable_coeFn v).integrableOn]
        exact integral_congr_ae (ae_restrict_of_ae (Lp.coeFn_add u v))
      map_smul' := fun c v => by
        rw [RingHom.id_apply,← integral_smul]
        exact integral_congr_ae (ae_restrict_of_ae (Lp.coeFn_smul c v)) }
  have hb (v : Lp ℝ 1 μ) : ‖P v‖ ≤ 1 * ‖v‖ := by
    rw [one_mul,L1.norm_eq_integral_norm]
    exact le_trans (norm_integral_le_integral_norm _) (integral_mono_measure
      Measure.restrict_le_self (Eventually.of_forall fun _ => norm_nonneg _)
      (L1.integrable_coeFn v).norm)
  exact ⟨P.mkContinuous 1 hb,fun _ => rfl⟩

theorem fubini [SigmaFinite μ] {ν : Measure ℝ} [SFinite ν]
    (h : Integrable q (μ.prod ν)) (h' : Integrable (value μ q) ν) :
    ⇑(∫ t, value μ q t ∂ν) =ᵐ[μ] fun x => ∫ t, q (x,t) ∂ν := by
  apply ae_eq_of_forall_setIntegral_eq_of_sigmaFinite
    (fun _ _ _ => (L1.integrable_coeFn _).integrableOn)
    (fun _ _ _ => h.integral_prod_left.integrableOn)
  intro s hs _
  obtain ⟨T,hT⟩ := test μ s
  rw [← hT,← T.integral_comp_comm h']
  have hi : Integrable q ((μ.restrict s).prod ν) :=
    h.mono_measure (Measure.prod_mono Measure.restrict_le_self le_rfl)
  rw [integral_integral_swap (f := fun x t => q (x,t)) hi]
  apply integral_congr_ae
  filter_upwards [h.prod_left_ae] with t ht
  rw [hT]
  exact integral_congr_ae (ae_restrict_of_ae (coe_value ht))

end Sections

end NonLocalLib.Application.E6Continue
