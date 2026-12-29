module
public import NonLocalLib.Application.P19BoundaryIff
public import NonLocalLib.Kernel.PerforatedBody
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# P19 · Explicit classes of nonconvex bodies for the two limits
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

-- claim: P19-t7-1@2
/-- A geometric alternative to testing lines. It suffices that the inner
layer has linear volume and the domain contains each point of density one. -/
theorem volume_gamma [NeZero d] (hd : d = k + 1) (hk : 0 < k)
    (L : Material W f K a β) (hin : 0 < ballInfluence d W)
    (hU : IsOpen U) (hb : Bornology.IsBounded U)
    (hδ : ∀ n, 0 < δ n) (ht : Tendsto δ atTop (𝓝 0)) (hM : 0 ≤ M) (hx : ∀ᵐ y ∂volume.restrict U, ‖x y‖ ≤ M)
    (hl : ThinLayer U B) (hi : includesDensityOne U) :
    (∀ v : ℕ → SliceField U (Body d), Tendsto v atTop (𝓝 x) →
      bodyLimit k x a β W ≤
        liminf (fun n => ENNReal.ofReal (Horizon.PD (δ n) W f (v n))) atTop) ∧
    (∃ v : ℕ → SliceField U (Body d), Tendsto v atTop (𝓝 x) ∧
      Tendsto (fun n => ENNReal.ofReal (Horizon.PD (δ n) W f (v n))) atTop
        (𝓝 (bodyLimit k x a β W))) :=
  body_gamma hd hk L hin hU hb hδ ht hM hx hl (hl.short hU hi)

-- claim: P19-t6-5@2
/-- In particular both convergence statements hold after removing any
finite family of compact convex bodies with interior from a bounded open
convex body. No trace on the holes or the outer surface is prescribed. -/
theorem perforated_limits [NeZero d] (hd : d = k + 1) (hk : 0 < k)
    (L : Material W f K a β) (hin : 0 < ballInfluence d W)
    (hD : IsOpen D) (hc : Convex ℝ D) (hb : Bornology.IsBounded D)
    (holes : Finset (Set (Body d)))
    (hh : ∀ F ∈ holes, Convex ℝ F ∧ IsCompact F ∧ (interior F).Nonempty)
    (h : U = D \ ⋃ F ∈ holes, F)
    (hδ : ∀ n, 0 < δ n) (ht : Tendsto δ atTop (𝓝 0)) (hM : 0 ≤ M) (hx : ∀ᵐ y ∂volume.restrict U, ‖x y‖ ≤ M) :
    Tendsto (fun n => ENNReal.ofReal (Horizon.PD (δ n) W f x)) atTop
      (𝓝 (bodyLimit k x a β W)) ∧
    (∀ v : ℕ → SliceField U (Body d), Tendsto v atTop (𝓝 x) →
      bodyLimit k x a β W ≤
        liminf (fun n => ENNReal.ofReal (Horizon.PD (δ n) W f (v n))) atTop) ∧
    (∃ v : ℕ → SliceField U (Body d), Tendsto v atTop (𝓝 x) ∧
      Tendsto (fun n => ENNReal.ofReal (Horizon.PD (δ n) W f (v n))) atTop
        (𝓝 (bodyLimit k x a β W))) := by
  subst U
  obtain ⟨hU,hi,B,hl⟩ := perforated_body hD hc hb holes hh
  exact ⟨body_limit hd hk L hin hU (hb.subset sdiff_subset) hδ ht hM hx hl (hl.short hU hi),
    volume_gamma hd hk L hin hU (hb.subset sdiff_subset) hδ ht hM hx hl hi⟩

#print axioms volume_gamma
#print axioms perforated_limits

end NonLocalLib.Application.P19.IntegralGeometry
