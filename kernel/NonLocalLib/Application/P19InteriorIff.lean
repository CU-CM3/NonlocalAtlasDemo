module
public import NonLocalLib.Application.P19BodyGamma
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# P19 · Recovery of the interior energy on arbitrary bounded open bodies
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

theorem match_extension [NeZero d] (hd : d = k + 1) (hk : 0 < k) (hq : ‖q‖ = 1)
    (L : Material W f K a β) (hin : 0 < ballInfluence d W)
    (hU : IsOpen U) (hb : Bornology.IsBounded U)
    (hO : IsOpen O) (hB : Bornology.IsBounded O) (hi : closure U ⊆ O)
    (hδ : ∀ n, 0 < δ n) (ht : Tendsto δ atTop (𝓝 0)) (hM : 0 ≤ M) (hx : ∀ᵐ y ∂volume.restrict U, ‖x y‖ ≤ M)
    (he : lefm k O (zeroOutside x) a β W = lefm k U (⇑x) a β W) :
    Tendsto (fun n => ENNReal.ofReal (Horizon.PD (δ n) W f x)) atTop
      (𝓝 (lefm k U (⇑x) a β W)) := by
  have hu := outer_lefm_limit hd hk hq L hin hU hb hO hB hi hδ ht hM hx
  rw [he] at hu
  refine tendsto_of_le_liminf_of_limsup_le
    (interior_lower hd hk L hin hU hb hδ ht hM hx (v := fun _ => x) tendsto_const_nhds) ?_
  exact (limsup_le_limsup (show (fun n => ENNReal.ofReal (Horizon.PD (δ n) W f x)) ≤ᶠ[atTop]
    (fun n => exteriorPrice hq W f (δ n) x) from
      .of_forall fun n => (exterior_bounds hq L hU hb (hδ n) x).1)).trans_eq hu.limsup_eq

theorem recover_extension [NeZero d] (hd : d = k + 1) (hk : 0 < k) (hq : ‖q‖ = 1)
    (L : Material W f K a β) (hin : 0 < ballInfluence d W)
    (hU : IsOpen U) (hb : Bornology.IsBounded U)
    (hO : IsOpen O) (hB : Bornology.IsBounded O) (hi : closure U ⊆ O)
    (hδ : ∀ n, 0 < δ n) (ht : Tendsto δ atTop (𝓝 0)) (hM : 0 ≤ M) (hx : ∀ᵐ y ∂volume.restrict U, ‖x y‖ ≤ M) :
    (∃ v : ℕ → SliceField U (Body d), Tendsto v atTop (𝓝 x) ∧
      Tendsto (fun n => ENNReal.ofReal (Horizon.PD (δ n) W f (v n))) atTop
        (𝓝 (lefm k U (⇑x) a β W))) ↔
    lefm k O (zeroOutside x) a β W = lefm k U (⇑x) a β W := by
  constructor
  · rintro ⟨v,hv,htv⟩
    obtain ⟨w,hw⟩ := has_version hU hM hx
    have h := compare_windows L hq hU hb hO hB hδ ht hM hw hi
    rw [← zero_lefm hd hk hq L hin hU hO hB hM hw,
      ← body_lefm hd hk hq L hin hU hb hM hw] at h
    exact half_price h ((full_lower hd hk hq L hin hU hb hO hB hδ ht hM hx hv).trans_eq htv.liminf_eq)
  exact fun he => ⟨fun _ => x,tendsto_const_nhds,match_extension hd hk hq L hin hU hb hO hB hi hδ ht hM hx he⟩

theorem fixed_extension [NeZero d] (hd : d = k + 1) (hk : 0 < k) (hq : ‖q‖ = 1)
    (L : Material W f K a β) (hin : 0 < ballInfluence d W)
    (hU : IsOpen U) (hb : Bornology.IsBounded U)
    (hO : IsOpen O) (hB : Bornology.IsBounded O) (hi : closure U ⊆ O)
    (hδ : ∀ n, 0 < δ n) (ht : Tendsto δ atTop (𝓝 0)) (hM : 0 ≤ M) (hx : ∀ᵐ y ∂volume.restrict U, ‖x y‖ ≤ M) :
    Tendsto (fun n => ENNReal.ofReal (Horizon.PD (δ n) W f x)) atTop
      (𝓝 (lefm k U (⇑x) a β W)) ↔
    lefm k O (zeroOutside x) a β W = lefm k U (⇑x) a β W :=
  ⟨fun h => (recover_extension hd hk hq L hin hU hb hO hB hi hδ ht hM hx).mp
    ⟨fun _ => x,tendsto_const_nhds,h⟩,
    match_extension hd hk hq L hin hU hb hO hB hi hδ ht hM hx⟩

#print axioms match_extension
#print axioms recover_extension
#print axioms fixed_extension

end NonLocalLib.Application.P19.IntegralGeometry
