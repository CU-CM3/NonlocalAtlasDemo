module
public import NonLocalLib.Application.P18InitialChord
public import NonLocalLib.Kernel.ExtendedChord
public import NonLocalLib.Kernel.ScreenUpper
public import NonLocalLib.Kernel.SectionCount
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# P18 · The translated cost of a scalar section in every direction
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.P18.ScalarSections
open MeasureTheory Filter Topology Set Metric
open scoped ENNReal NNReal RealInnerProductSpace
open Module NonLocalLib.Kernel.Slicing NonLocalLib.Kernel.SliceLimit
variable {U O A : Set (Body 2)} {w : Body 2 → ℝ} {q e : Body 2}
    {J f : ℝ → ℝ} {a b K C M B ε : ℝ} {δ : ℕ → ℝ}

def Variation.lineSquare (s : Variation U A w) (e : Body 2) (z : Screen e) :=
  ∫⁻ t, ENNReal.ofReal (bulkLine s e (NonLocalLib.Kernel.Slicing.point e z t) ^ 2)

theorem Variation.line_mean (s : Variation U A w) (he : ‖e‖ = 1) (a b : ℝ) :
    (∫⁻ z : Screen e, ENNReal.ofReal a * s.lineSquare e z + ENNReal.ofReal b * encounters e A z) =
    ENNReal.ofReal a * bulkMass U (fun x => ⟪s.grad x,e⟫) +
      ENNReal.ofReal b * total e A := by
  have hi : Integrable (bulkLine s e) volume :=
    (show IntegrableOn (fun x => ⟪s.grad x,e⟫) U volume from
      Integrable.inner_const (𝕜 := ℝ) s.density e).integrable_indicator s.domain.measurableSet
  obtain ⟨hm,hb⟩ := frame_lintegral he (hi.aemeasurable.pow_const 2).ennreal_ofReal
  have h : AEMeasurable (fun z => ENNReal.ofReal a * s.lineSquare e z) volume :=
    aemeasurable_const.mul hm
  rw [lintegral_add_left' h,lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  have heq : (∫⁻ z : Screen e, s.lineSquare e z) = bulkMass U fun x => ⟪s.grad x,e⟫ := by
    refine hb.trans ?_
    rw [bulkMass,← lintegral_indicator s.domain.measurableSet]
    exact lintegral_congr fun x => by by_cases hx : x ∈ U <;> simp [bulkLine,hx]
  rw [heq]
  rfl

theorem Variation.line_angular (s : Variation U A w) (hq : ‖q‖ = 1)
    (ha : 0 < a) (hb : 0 < b) (ξ : Body 2) :
    ∀ᵐ z : Screen (direction q ξ) ∂volume, ∀ t : ℝ,
      let p := (ξ,NonLocalLib.Kernel.Slicing.point (direction q ξ) z t)
      griffith (windowSet U (direction q) p) a b ((transverse 2).sectionAt (direction q) w p) ≤
        ENNReal.ofReal a * s.lineSquare (direction q ξ) z +
        ENNReal.ofReal b * encounters (direction q ξ) A z := by
  have he := dir_unit hq ξ
  have hd : finrank ℝ (Body 2) = 1+1 := finrank_euclideanSpace_fin ..
  filter_upwards [(s.directional he).special hd he] with z hz
  intro t
  let e := direction q ξ
  let p := (ξ,NonLocalLib.Kernel.Slicing.point e z t)
  have hdom : windowSet U (direction q) p = slide t ⁻¹' chord U e z := by
    ext y
    simp only [windowSet,mem_preimage,p,shift_reading,chord,slide,e,add_comm y t]
  have hval : (transverse 2).sectionAt (direction q) w p =
      (w ∘ NonLocalLib.Kernel.Slicing.point e z) ∘ slide t := by
    funext y
    simp only [Projection.sectionAt,p,shift_reading,Function.comp_apply,slide,e,add_comm y t]
    rfl
  dsimp only
  rw [hdom,hval]
  exact hz.cost_at_origin ha hb t

#print axioms Variation.line_mean
#print axioms Variation.line_angular

end NonLocalLib.Application.P18.ScalarSections
