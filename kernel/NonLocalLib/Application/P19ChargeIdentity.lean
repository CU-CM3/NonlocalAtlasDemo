module
public import NonLocalLib.Application.P19ExtensionBudget
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# P19 · Exact boundary charge, including infinite energies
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
open NonLocalLib.Application.P19.BoundedDeformation NonLocalLib.Application.P19
open NonLocalLib.Application.P18P19.BondFlow NonLocalLib.Kernel.Trajectory
variable {x u₀ v₀ : SliceField U (Body d)} {ρ T B C : ℝ} {load dload y : ℝ → SliceField U (Body d)}
variable {l : Radial} {p : Profile} {g : ℕ → Radial} {X V : ℕ → ℝ → SliceField U (Body d)}

/-- The zero-extension convention for force counts the whole jump cost. -/
def charged [NeZero d] (k : ℕ) (x : SliceField U (Body d))
    (a β : ℝ) (W : ℝ → ℝ) :=
  lefm k U (⇑x) a β W + boundaryCost k U (zeroOutside x) β W

theorem extension_identity [NeZero d] (hd : d = k + 1) (hk : 0 < k) (hq : ‖q‖ = 1)
    (L : Material W f K a β) (hin : 0 < ballInfluence d W)
    (hU : IsOpen U) (hb : Bornology.IsBounded U)
    (hO : IsOpen O) (hB : Bornology.IsBounded O) (hi : closure U ⊆ O)
    (hl : ThinLayer U B) (hM : 0 ≤ M) (hx : ∀ᵐ y ∂volume.restrict U, ‖x y‖ ≤ M) :
    lefm k O (zeroOutside x) a β W = charged k x a β W := by
  obtain ⟨w,hw⟩ := has_version hU hM hx
  rcases lt_or_eq_of_le (le_top : lefm k U (⇑x) a β W ≤ ∞) with hf|hf
  · have he := (extension_iff hd hk hq L hin hU hb hO hB hi hl hM hw).mpr hf
    exact split_extension hd hk hq L hin hU hb hO hB hi hM hw he
  have hh := (controlled_extension hd hk hq L hin hU hb hO hB hi hl hM hw).1
  rw [charged,hf,top_add]
  exact top_unique (hf ▸ hh)

theorem outer_price [NeZero d] (hd : d = k + 1) (hk : 0 < k) (hq : ‖q‖ = 1)
    (L : Material W f K a β) (hin : 0 < ballInfluence d W)
    (hU : IsOpen U) (hb : Bornology.IsBounded U)
    (hl : ThinLayer U B) (hO : IsOpen O) (hB : Bornology.IsBounded O)
    (hi : closure U ⊆ O) (hM : 0 ≤ M) (hw : BoundedVersion x w M) :
    price hq O W a β w = charged k x a β W := by
  have hx : ∀ᵐ y ∂volume.restrict U, ‖x y‖ ≤ M := by
    filter_upwards [hw.2.2.2] with y hy
    exact hy ▸ hw.2.2.1 y
  exact (zero_lefm hd hk hq L hin hU hO hB hM hw).symm.trans
    (extension_identity hd hk hq L hin hU hb hO hB hi hl hM hx)

theorem outer_lefm_limit [NeZero d] (hd : d = k + 1) (hk : 0 < k) (hq : ‖q‖ = 1)
    (L : Material W f K a β) (hin : 0 < ballInfluence d W)
    (hU : IsOpen U) (hb : Bornology.IsBounded U)
    (hO : IsOpen O) (hB : Bornology.IsBounded O) (hi : closure U ⊆ O)
    (hδ : ∀ n, 0 < δ n) (ht : Tendsto δ atTop (𝓝 0)) (hM : 0 ≤ M) (hx : ∀ᵐ y ∂volume.restrict U, ‖x y‖ ≤ M) :
    Tendsto (fun n => exteriorPrice hq W f (δ n) x) atTop
      (𝓝 (lefm k O (zeroOutside x) a β W)) := by
  obtain ⟨w,hw⟩ := has_version hU hM hx
  rw [zero_lefm hd hk hq L hin hU hO hB hM hw]
  exact outer_limit L hq hU hb hO hB hδ ht hM hw hi

#print axioms extension_identity
#print axioms outer_price
#print axioms outer_lefm_limit

end NonLocalLib.Application.P19.IntegralGeometry
