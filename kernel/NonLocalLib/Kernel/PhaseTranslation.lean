module
public import NonLocalLib.Kernel.PhaseScreen
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# A dimension-independent translation estimate for diffuse fracture
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Kernel.PhaseField
open MeasureTheory Filter Topology Set Metric
open scoped ENNReal NNReal RealInnerProductSpace
open Module NonLocalLib.Kernel.Slicing NonLocalLib.Kernel.SliceLimit
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {e : E} {k : ℕ} {U : Set E}
    {u v : E → ℝ} {G F : E → E} {h ε η : ℝ}

def diffuseBound (v : E → ℝ) (F G : E → E) (ε : ℝ) :=
  8 / ε * (∫ x, v x ^ 2) + 8 * ε * (∫ x, ‖F x‖ ^ 2) + 4 * (∫ x, elastic v G x)

theorem integrate_controls {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {L A B C : α → ℝ} (hl : Integrable L μ) (ha : Integrable A μ) (hb : Integrable B μ)
    (hc : Integrable C μ) (hε : 0 < ε)
    (hp : ∀ᵐ z ∂μ, L z ≤ 8 * A z + 8 * ε ^ 2 * B z + 4 * ε * C z) :
    (∫ z, L z ∂μ) ≤ ε * (8 / ε * (∫ z, A z ∂μ) + 8 * ε * (∫ z, B z ∂μ) +
      4 * (∫ z, C z ∂μ)) := by
  have h₁ := ha.const_mul 8
  have h₂ := hb.const_mul (8*ε^2)
  have h₃ := hc.const_mul (4*ε)
  refine (integral_mono_ae hl ((h₁.add h₂).add h₃) hp).trans_eq ?_
  have h₄ : Integrable (fun z => 8 * A z + 8 * ε ^ 2 * B z) μ := h₁.add h₂
  simp only [Pi.add_def]
  rw [integral_add h₄ h₃,integral_add h₁ h₂,integral_const_mul,
    integral_const_mul,integral_const_mul]
  field_simp

/-- Only the weak identities and the diffuse energies are used. -/
theorem WeakField.translation_gap (H : WeakField u G) (V : WeakField v F)
    (hd : finrank ℝ E = k+1) (he : ‖e‖ = 1) (hh : 0 < h) (hs : h ≤ ε)
    (hv : ∀ᵐ x ∂volume, v x ∈ Icc (0:ℝ) 1) :
    (∫ x, gap u e h x) ≤ ε * diffuseBound v F G ε := by
  have h₁ := H.gap_int e hh
  have h₂ := H.elastic_int V hv
  have i₁ := (split_integrable he V.square).integral_prod_right
  have i₂ := (split_integrable he V.energy).integral_prod_right
  have i₃ := (split_integrable he h₂).integral_prod_right
  rw [split_integral he h₁,diffuseBound,split_integral he V.square,
    split_integral he V.energy,split_integral he h₂]
  exact integrate_controls (split_integrable he h₁).integral_prod_right i₁ i₂ i₃
    (hh.trans_le hs) (H.screen_gap V hd he hh hs hv)

#print axioms integrate_controls
#print axioms WeakField.translation_gap

end NonLocalLib.Kernel.PhaseField
