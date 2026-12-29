module
public import NonLocalLib.Kernel.TestFamily
public import NonLocalLib.Kernel.ScreenWork
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Summable one-dimensional bulk and jump profiles with an integrated variation envelope
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Kernel.Slicing
open MeasureTheory Filter Topology Set Metric
open scoped ENNReal NNReal RealInnerProductSpace
open NonLocalLib.Kernel.SliceLimit (Test)
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {e : E}
variable {D : Set E} {v φ : E → ℝ}

/-- Selectors for the per-line data. No assumption of joint Borel
measurability of the selectors enters this definition. -/
structure SectionField (D : Set E) (v : E → ℝ) (e : E) where
  sites : Screen e → Set ℝ
  density : Screen e → ℝ → ℝ
  atoms : Screen e → ℝ → ℝ
  majorant : Screen e → ℝ
  finite : Integrable majorant volume
  law : ∀ᵐ z : Screen e ∂volume,
    SpecialLine (chord D e z) (sites z) (v ∘ point e z) (density z) (atoms z) ∧
    lineVariation (sites z) (density z) (atoms z) ≤ majorant z

theorem SectionVariation.fields (h : SectionVariation D v e) :
    Nonempty (SectionField D v e) := by
  obtain ⟨G,hG,hs⟩ := h
  let P := fun (z : Screen e) S f g =>
    SpecialLine (chord D e z) S (v ∘ point e z) f g ∧ lineVariation S f g ≤ G z
  have hex (z : Screen e) : ∃ S f g, (∃ S' f' g', P z S' f' g') → P z S f g := by
    by_cases hz : ∃ S f g, P z S f g
    · obtain ⟨S,f,g,h⟩ := hz
      exact ⟨S,f,g,fun _ => h⟩
    exact ⟨∅,0,0,fun h => (hz h).elim⟩
  choose S f g hp using hex
  exact ⟨⟨S,f,g,G,hG,hs.mono fun z hz => hp z hz⟩⟩

def SectionField.reading (h : SectionField D v e) (z : Screen e) (φ : E → ℝ) : ℝ :=
  (∫ t, h.density z t * φ (point e z t)) +
    ∫ t in h.sites z, h.atoms z t * φ (point e z t) ∂Measure.count

theorem SectionField.passes (h : SectionField D v e) (he : ‖e‖ = 1) :
    ∀ᵐ z : Screen e ∂volume, Passes D (h.reading z) := by
  filter_upwards [h.law] with z hz
  have hm := (isometry_point he z).continuous.measurable
  exact (weighted_pass D hz.1.volume hm).add (weighted_pass D hz.1.surface hm)

theorem SectionField.bound (h : SectionField D v e) (hφ : Interior D φ) :
    ∀ᵐ z : Screen e ∂volume, ‖h.reading z φ‖ ≤ h.majorant z := by
  filter_upwards [h.law] with z hz
  have hb {a : ℝ → ℝ} {μ : Measure ℝ} (hi : Integrable a μ) :
      ‖∫ t, a t * φ (point e z t) ∂μ‖ ≤ ∫ t, ‖a t‖ ∂μ := by
    apply norm_integral_le_of_norm_le hi.norm
    filter_upwards with t
    rw [norm_mul,Real.norm_of_nonneg (hφ.bound _).1]
    exact mul_le_of_le_one_right (norm_nonneg _) (hφ.bound _).2
  exact (norm_add_le _ _).trans ((add_le_add (hb hz.1.volume) (hb hz.1.surface)).trans hz.2)

#print axioms SectionVariation.fields
#print axioms SectionField.passes
#print axioms SectionField.bound

end NonLocalLib.Kernel.Slicing
