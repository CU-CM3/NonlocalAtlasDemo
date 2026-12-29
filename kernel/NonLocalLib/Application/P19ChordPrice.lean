module
public import NonLocalLib.Application.P19AxialSquare
public import NonLocalLib.Kernel.ExtendedChord
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# P19 · Directional estimates from actual SBD data
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.P19.IntegralGeometry
open MeasureTheory Filter Topology Set Metric
open scoped ENNReal NNReal RealInnerProductSpace
open Module NonLocalLib.Kernel.Slicing NonLocalLib.Kernel.SliceLimit
open NonLocalLib.Application.P19Slicing NonLocalLib.Application.P19.IntegralGeometry
variable {d k : ℕ} {D U O : Set (Body d)} {w u : Body d → Body d}
variable {q e : Body d} {W f : ℝ → ℝ} {K a β M ε : ℝ} {δ : ℕ → ℝ}

theorem Deformation.chord_upper (s : Deformation k U w) (hd : d = k+1)
    (hq : ‖q‖ = 1) (ha : 0 < a) (hβ : 0 < β) (ξ : Body d) :
    ∀ᵐ z : Screen (direction q ξ) ∂volume, ∀ t : ℝ,
      let p := (ξ,NonLocalLib.Kernel.Slicing.point (direction q ξ) z t)
      griffith (windowSet U (direction q) p) a β ((longitudinal hq).sectionAt (direction q) w p) ≤
        ENNReal.ofReal a * s.lineSquare (direction q ξ) z +
        ENNReal.ofReal β * encounters (direction q ξ) s.carrier z := by
  have he := dir_unit hq ξ
  have he' : finrank ℝ (Body d) = k+1 := (finrank_euclideanSpace_fin ..).trans hd
  filter_upwards [(s.project he).special he' he] with z hz
  intro t
  let e := direction q ξ
  let p := (ξ,NonLocalLib.Kernel.Slicing.point e z t)
  have hdom : windowSet U (direction q) p = slide t ⁻¹' chord U e z := by
    ext y
    simp only [windowSet,mem_preimage,p,shift_reading,chord,slide,e,add_comm y t]
  have hval : (longitudinal hq).sectionAt (direction q) w p =
      (((fun x => ⟪w x,e⟫) ∘ NonLocalLib.Kernel.Slicing.point e z) ∘ slide t) := by
    funext y
    simp only [Projection.sectionAt,p,shift_reading,Function.comp_apply,slide,e,add_comm y t]
    rfl
  dsimp only
  rw [hdom,hval]
  exact hz.cost_at_origin ha hβ t

#print axioms Deformation.chord_upper

end NonLocalLib.Application.P19.IntegralGeometry
