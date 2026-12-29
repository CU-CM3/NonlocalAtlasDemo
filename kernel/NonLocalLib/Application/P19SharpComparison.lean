module
public import NonLocalLib.Kernel.WholeUpper
public import NonLocalLib.Application.P19WorkData
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# P19 · Sharp exterior comparison and the least uniform initial bound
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

/-- The initial cost on any surrounding domain controls the exact
all-origin potential, without a loss of two or any boundary geometry. -/
theorem sharp_exterior [NeZero d] (hd : d = k + 1) (hk : 0 < k) (hq : ‖q‖ = 1)
    (L : Material W f K a β) (hin : 0 < ballInfluence d W)
    (hU : IsOpen U) (hb : Bornology.IsBounded U)
    (hO : IsOpen O) (hB : Bornology.IsBounded O) (hi : closure U ⊆ O)
    (hM : 0 ≤ M) (hx : ∀ᵐ z ∂volume.restrict U, ‖x z‖ ≤ M) (he : 0 < ε) :
    exteriorPrice hq W f ε x ≤ lefm k O (zeroOutside x) a β W := by
  obtain ⟨w,hw⟩ := has_version hU hM hx
  rw [zero_lefm hd hk hq L hin hU hO hB hM hw]
  rw [exteriorPrice,← hw.cost (longitudinal hq) hU L.meas L.profile.measurable he]
  exact (longitudinal hq).whole_upper hq (normalization_nonneg d) L.cap L.meas L.bound
    L.concave L.continuous L.initial L.start L.stop hU hb hw.1 hw.mem hM hw.2.2.1
    hO hB hi hw.2.1 he

/-- On every null sequence, the least upper bound already equals the
extension energy. This remains valid at infinite energy. -/
theorem sharp_sup [NeZero d] (hd : d = k + 1) (hk : 0 < k) (hq : ‖q‖ = 1)
    (L : Material W f K a β) (hin : 0 < ballInfluence d W)
    (hU : IsOpen U) (hb : Bornology.IsBounded U)
    (hO : IsOpen O) (hB : Bornology.IsBounded O) (hi : closure U ⊆ O)
    (hM : 0 ≤ M) (hx : ∀ᵐ z ∂volume.restrict U, ‖x z‖ ≤ M)
    (hδ : ∀ n, 0 < δ n) (ht : Tendsto δ atTop (𝓝 0)) :
    (⨆ n, exteriorPrice hq W f (δ n) x) = lefm k O (zeroOutside x) a β W := by
  refine le_antisymm (iSup_le fun n =>
    sharp_exterior hd hk hq L hin hU hb hO hB hi hM hx (hδ n)) ?_
  exact le_of_tendsto (outer_lefm_limit hd hk hq L hin hU hb hO hB hi hδ ht hM hx)
    (.of_forall fun n => le_iSup (fun i => exteriorPrice hq W f (δ i) x) n)

#print axioms sharp_exterior
#print axioms sharp_sup

end NonLocalLib.Application.P19.IntegralGeometry
