module
public import NonLocalLib.Application.P19HalfCost
public import NonLocalLib.Kernel.WindowShort
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# P19 · Interior pairs and the full horizon on nonconvex bodies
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

theorem enclosure (hb : Bornology.IsBounded U) :
    ∃ O, IsOpen O ∧ Bornology.IsBounded O ∧ closure U ⊆ O ∧ Convex ℝ O := by
  obtain ⟨R,hR⟩ := hb.closure.exists_norm_le
  refine ⟨ball 0 (R+1),isOpen_ball,isBounded_ball,?_,convex_ball _ _⟩
  intro y hy
  rw [mem_ball,dist_zero_right]
  exact (hR y hy).trans_lt (lt_add_one R)

/-- Without an interior trace assumption, the sum of the two LEFM terms
is exact even when one price is infinite. The exterior observation set
may be any convex open bounded enclosure. -/
theorem enclosed_limit [NeZero d] (hd : d = k + 1) (hk : 0 < k) (hq : ‖q‖ = 1)
    (L : Material W f K a β) (hin : 0 < ballInfluence d W)
    (hU : IsOpen U) (hb : Bornology.IsBounded U)
    (hO : IsOpen O) (hB : Bornology.IsBounded O) (hi : closure U ⊆ O)
    (hc : Convex ℝ O) (hs : shortChords U)
    (hδ : ∀ n, 0 < δ n) (ht : Tendsto δ atTop (𝓝 0)) (hM : 0 ≤ M) (hx : ∀ᵐ y ∂volume.restrict U, ‖x y‖ ≤ M) :
    Tendsto (fun n => ENNReal.ofReal (Horizon.PD (δ n) W f x)) atTop
      (𝓝 ((lefm k O (zeroOutside x) a β W + lefm k U (⇑x) a β W)/2)) := by
  obtain ⟨w,hw⟩ := has_version hU hM hx
  rw [← center_lefm hd hk hq L hin hU hb hO hB hM hw]
  refine ((longitudinal hq).window_short (longitudinal_even hq)
    hq (normalization_nonneg d) L.cap L.meas L.bound L.nonneg L.concave L.continuous L.initial
    L.start L.stop hU hb hδ ht hw.1 hw.mem hM hw.2.2.1 hO hB hi hc hs hw.2.1).congr' ?_
  filter_upwards with n
  rw [physical_slice L hq hU hb (hδ n)]
  exact hw.cost (longitudinal hq) hU L.meas L.profile.measurable (hδ n) _ _

#print axioms enclosure
#print axioms enclosed_limit

end NonLocalLib.Application.P19.IntegralGeometry
