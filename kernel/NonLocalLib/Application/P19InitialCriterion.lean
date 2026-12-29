module
public import NonLocalLib.Application.P19ChargeIdentity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# P19 · When a uniform initial energy bound exists on a rough body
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

theorem exterior_bounds (hq : ‖q‖ = 1) (L : Material W f K a β)
    (hU : IsOpen U) (hb : Bornology.IsBounded U)
    (he : 0 < ε) (x : SliceField U (Body d)) :
    ENNReal.ofReal (Horizon.PD ε W f x) ≤ exteriorPrice hq W f ε x ∧
    exteriorPrice hq W f ε x ≤ 2 * ENNReal.ofReal (Horizon.PD ε W f x) := by
  constructor
  · rw [physical_slice L hq hU hb he]
    unfold exteriorPrice Projection.potential
    exact lintegral_mono_set (subset_univ U)
  exact le_trans le_self_add (exact_count L hq hU hb he x).le

/-- A criterion on any bounded open body, without convexity or a layer
estimate. Finiteness concerns the actual zero extension in a surrounding
open set. The equivalence holds for each shrinking sequence separately. -/
theorem initial_iff [NeZero d] (hd : d = k + 1) (hk : 0 < k) (hq : ‖q‖ = 1)
    (L : Material W f K a β) (hin : 0 < ballInfluence d W)
    (hU : IsOpen U) (hb : Bornology.IsBounded U)
    (hO : IsOpen O) (hB : Bornology.IsBounded O) (hi : closure U ⊆ O)
    (hδ : ∀ n, 0 < δ n) (ht : Tendsto δ atTop (𝓝 0)) (hM : 0 ≤ M) (hx : ∀ᵐ y ∂volume.restrict U, ‖x y‖ ≤ M) :
    (∃ C : ℝ, ∀ n, Horizon.PD (δ n) W f x ≤ C) ↔
      lefm k O (zeroOutside x) a β W < ∞ := by
  have h := outer_lefm_limit hd hk hq L hin hU hb hO hB hi hδ ht hM hx
  have he := fun i => exterior_bounds hq L hU hb (hδ i) x
  constructor
  · rintro ⟨R,hR⟩
    refine (le_of_tendsto h (.of_forall fun n => ((he n).2.trans
      (mul_le_mul_right (ENNReal.ofReal_le_ofReal (hR n)) 2)))).trans_lt ?_
    exact ENNReal.mul_lt_top (by simp) ENNReal.ofReal_lt_top
  intro hf
  have hreal := (ENNReal.tendsto_toReal hf.ne).comp h
  obtain ⟨C,hC⟩ := hreal.bddAbove_range
  refine ⟨C,fun n => ?_⟩
  have htop : exteriorPrice hq W f (δ n) x < ∞ :=
    (he n).2.trans_lt (ENNReal.mul_lt_top (by simp) ENNReal.ofReal_lt_top)
  have hle := ENNReal.toReal_mono htop.ne (he n).1
  rw [ENNReal.toReal_ofReal (pd_nonnegative L hU hb (hδ n) x)] at hle
  exact hle.trans (hC ⟨n,rfl⟩)

#print axioms exterior_bounds
#print axioms initial_iff

end NonLocalLib.Application.P19.IntegralGeometry
