module
public import NonLocalLib.Application.P19SlitCharge
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# P19 · Removal of arbitrary relatively closed sets of volume zero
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
/-- One sequence of radii, all strong L² competitors and a constant
recovery sequence. The limit is computed on the filled domain, with
no regularity or finite surface measure required of the removed set. -/
theorem slit_gamma [NeZero d] (hd : d = k + 1) (hk : 0 < k)
    (L : Material W f K a β) (hin : 0 < ballInfluence d W)
    (hU : IsOpen U) (hD : IsOpen D) (hb : Bornology.IsBounded D)
    (hi : U ⊆ D) (h : U =ᵐ[volume] D) (hM : 0 ≤ M) (hx : ∀ᵐ y ∂volume.restrict U, ‖x y‖ ≤ M)
    (hδ : ∀ n, 0 < δ n) (ht : Tendsto δ atTop (𝓝 0))
    (hl : ThinLayer D B) (hs : shortChords D) :
    Tendsto (fun n => ENNReal.ofReal (Horizon.PD (δ n) W f x)) atTop
      (𝓝 (bodyLimit k (transportField (Measure.restrict_congr_set h) x) a β W)) ∧
    ∀ v : ℕ → SliceField U (Body d), Tendsto v atTop (𝓝 x) →
      bodyLimit k (transportField (Measure.restrict_congr_set h) x) a β W ≤
        liminf (fun n => ENNReal.ofReal (Horizon.PD (δ n) W f (v n))) atTop := by
  have hm := slit_bound h hx
  constructor
  · exact (body_limit hd hk L hin hD hb hδ ht hM hm hl hs).congr'
      (.of_forall fun n => (slit_potential L hU hD hb hi h (hδ n) x).symm)
  intro v hv
  simp_rw [fun n => slit_potential L hU hD hb hi h (hδ n) (v n)]
  exact body_lower hd hk L hin hD hb hδ ht hM hm hl
    (transport_lim (Measure.restrict_congr_set h) hv)

#print axioms slit_gamma

end NonLocalLib.Application.P19.IntegralGeometry
