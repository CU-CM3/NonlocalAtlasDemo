module
public import NonLocalLib.Application.P19EnclosedLimit
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# P19 · The pointwise and variational limits for one-sided starts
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

/-- A lower inequality without any chord condition on the domain or
uniform bound on the competing sequence. -/
theorem body_lower [NeZero d] (hd : d = k + 1) (hk : 0 < k)
    (L : Material W f K a β) (hin : 0 < ballInfluence d W)
    (hU : IsOpen U) (hb : Bornology.IsBounded U)
    (hδ : ∀ n, 0 < δ n) (ht : Tendsto δ atTop (𝓝 0)) (hM : 0 ≤ M) (hx : ∀ᵐ y ∂volume.restrict U, ‖x y‖ ≤ M)
    (hl : ThinLayer U B)
    {v : ℕ → SliceField U (Body d)} (hv : Tendsto v atTop (𝓝 x)) :
    bodyLimit k x a β W ≤
      liminf (fun n => ENNReal.ofReal (Horizon.PD (δ n) W f (v n))) atTop := by
  have hq := (axes d).norm_eq_one 0
  obtain ⟨O,hO,hB,hi⟩ := surrounding hb
  obtain ⟨w,hw⟩ := has_version hU hM hx
  rw [← center_formula hd hk hq L hin hU hb hO hB hi hl hM hw]
  exact lower_price L hq hU hb hO hB hδ ht hM hw hv

-- claim: P19-t6-5@2
/-- Pointwise limit of the full-horizon potential with starts in the
body. Interior cracks cost the full surface density. A jump of the
zero extension on the frontier costs half that density. -/
theorem body_limit [NeZero d] (hd : d = k + 1) (hk : 0 < k)
    (L : Material W f K a β) (hin : 0 < ballInfluence d W)
    (hU : IsOpen U) (hb : Bornology.IsBounded U)
    (hδ : ∀ n, 0 < δ n) (ht : Tendsto δ atTop (𝓝 0)) (hM : 0 ≤ M) (hx : ∀ᵐ y ∂volume.restrict U, ‖x y‖ ≤ M)
    (hl : ThinLayer U B) (hs : shortChords U) :
    Tendsto (fun n => ENNReal.ofReal (Horizon.PD (δ n) W f x)) atTop
      (𝓝 (bodyLimit k x a β W)) := by
  have hq := (axes d).norm_eq_one 0
  obtain ⟨O,hO,hB,hi,hc⟩ := enclosure hb
  have he := enclosed_limit hd hk hq L hin hU hb hO hB hi hc hs hδ ht hM hx
  rw [extension_identity hd hk hq L hin hU hb hO hB hi hl hM hx, charged,half_sum] at he
  exact he

-- claim: P19-t7-1@2
/-- Both clauses of the strong L² Γ-limit at every essentially bounded
target. The sequence in the lower inequality need not be bounded in L∞.
The corrected value uses the boundary term appropriate to one-sided starts. -/
theorem body_gamma [NeZero d] (hd : d = k + 1) (hk : 0 < k)
    (L : Material W f K a β) (hin : 0 < ballInfluence d W)
    (hU : IsOpen U) (hb : Bornology.IsBounded U)
    (hδ : ∀ n, 0 < δ n) (ht : Tendsto δ atTop (𝓝 0)) (hM : 0 ≤ M) (hx : ∀ᵐ y ∂volume.restrict U, ‖x y‖ ≤ M)
    (hl : ThinLayer U B) (hs : shortChords U) :
    (∀ v : ℕ → SliceField U (Body d), Tendsto v atTop (𝓝 x) →
      bodyLimit k x a β W ≤
        liminf (fun n => ENNReal.ofReal (Horizon.PD (δ n) W f (v n))) atTop) ∧
    (∃ v : ℕ → SliceField U (Body d), Tendsto v atTop (𝓝 x) ∧
      Tendsto (fun n => ENNReal.ofReal (Horizon.PD (δ n) W f (v n))) atTop
        (𝓝 (bodyLimit k x a β W))) :=
  ⟨fun _ hv => body_lower hd hk L hin hU hb hδ ht hM hx hl hv,
    fun _ => x,tendsto_const_nhds,body_limit hd hk L hin hU hb hδ ht hM hx hl hs⟩

#print axioms body_lower
#print axioms body_limit
#print axioms body_gamma

end NonLocalLib.Application.P19.IntegralGeometry
