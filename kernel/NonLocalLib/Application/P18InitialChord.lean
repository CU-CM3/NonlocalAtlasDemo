module
public import NonLocalLib.Kernel.ProfileToFinite
public import NonLocalLib.Kernel.SlicedIntegralBudget
public import NonLocalLib.Application.P18GradientBudget
public import NonLocalLib.Application.P18Initial
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# P18 · Control every direction from the initial planar Griffith energy
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.P18.ScalarSections
open MeasureTheory Filter Topology Set Metric
open scoped ENNReal NNReal RealInnerProductSpace
open Module NonLocalLib.Kernel.Slicing NonLocalLib.Kernel.SliceLimit
variable {D J U : Set (Body 2)} {u w : Body 2 → ℝ} {q e x : Body 2}
variable {M K a β : ℝ} {W f : ℝ → ℝ}

def bulkLine (s : Variation U J u) (e : Body 2) :=
  U.indicator fun x => ⟪s.grad x,e⟫

theorem line_bulk (s : Variation U J u) (he : ‖e‖ = 1) :
    AEMeasurable (fun z : Screen e => ∫⁻ t, ENNReal.ofReal (bulkLine s e (NonLocalLib.Kernel.Slicing.point e z t) ^ 2)) volume ∧
    (∫⁻ z : Screen e, ∫⁻ t, ENNReal.ofReal (bulkLine s e (NonLocalLib.Kernel.Slicing.point e z t) ^ 2)) ≤
      gradientMass U s.grad := by
  have hi : Integrable (bulkLine s e) volume :=
    (show IntegrableOn (fun x => ⟪s.grad x,e⟫) U volume from Integrable.inner_const (𝕜 := ℝ) s.density e).integrable_indicator
      s.domain.measurableSet
  obtain ⟨hm,hb⟩ := frame_lintegral he (hi.aemeasurable.pow_const 2).ennreal_ofReal
  refine ⟨hm,le_trans hb.le ?_⟩
  rw [gradientMass,← lintegral_indicator s.domain.measurableSet]
  apply lintegral_mono
  intro x
  by_cases hx : x ∈ U
  · simp only [bulkLine,indicator_of_mem hx]
    apply ENNReal.ofReal_le_ofReal
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) ((abs_real_inner_le_norm _ _).trans_eq
      (by rw [he,mul_one])) _
  simp [bulkLine,hx]

theorem line_finite (s : Variation U J u) (he : ‖e‖ = 1)
    (hg : gradientMass U s.grad < ∞) (hj : surface 1 (Body 2) J < ∞)
    (ha : 0 ≤ a) (hb : 0 ≤ β) :
    ∀ᵐ z : Screen e ∂volume,
      FiniteSBV (chord U e z) (u ∘ NonLocalLib.Kernel.Slicing.point e z) ∧
      griffith (chord U e z) a β (u ∘ NonLocalLib.Kernel.Slicing.point e z) ≤
        ENNReal.ofReal a * (∫⁻ t, ENNReal.ofReal (bulkLine s e (NonLocalLib.Kernel.Slicing.point e z t) ^ 2)) +
        ENNReal.ofReal β * encounters e J z := by
  have hd : finrank ℝ (Body 2) = 1+1 := by simp [Body]
  obtain ⟨hm,hc⟩ := line_bulk s he
  filter_upwards [(s.directional he).special hd he,s.cover.finite_sections hd he hj,
    ae_lt_top' hm (hc.trans_lt hg).ne] with z h hz ht
  apply h.finite_cost hz _ _ ha hb
  · intro t h'
    exact (sign_nonzero _ _ _ _).mpr (s.nonzero _ h')
  apply (memLp_two_iff_integrable_sq h.volume.aestronglyMeasurable).mpr
  exact ⟨(h.volume.aemeasurable.pow_const 2).aestronglyMeasurable,(hasFiniteIntegral_iff_ofReal
    (.of_forall fun _ => sq_nonneg _)).mpr ht⟩

#print axioms line_bulk
#print axioms line_finite

end NonLocalLib.Application.P18.ScalarSections
