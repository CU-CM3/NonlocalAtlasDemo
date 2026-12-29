module
public import NonLocalLib.Application.P19TestRegion
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# P19 · Interior convergence for the two choices of test increment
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
open NonLocalLib.Kernel.BondPassage
variable {ξ : Body d} {L : Body d → ℝ} {μ : Measure (Body d)}
    {φ : Body d → Body d} {df : ℝ → ℝ}
variable {z : ℕ → SliceField U (Body d)} {t : ℝ}

theorem region_work [NeZero d] (s : Deformation k U (⇑x)) (hd : d = k+1)
    (R : Material W f K a β) (H : Law f df a β) (hin : 0 < ballInfluence d W)
    (hb : Bornology.IsBounded U) (hD : IsOpen D) (hsub : D ⊆ U) (hq : ‖q‖ = 1)
    (hδ : ∀ n, 0 < δ n) (ht : Tendsto δ atTop (𝓝 0))
    (hc : ∀ n, Horizon.PD (δ n) W f (z n) ≤ C)
    (hz : Tendsto z atTop (𝓝 x)) (he : fractureEnergy s (axes d) a β W < ∞)
    (hφ : ContDiff ℝ 1 φ) (hk : HasCompactSupport φ) (hs : tsupport φ ⊆ D)
    (hl : Measurable L) (hL : ∀ ξ, radius ξ ≤ 1 → L ξ ∈ Ioc (0:ℝ) 1) :
    Tendsto (fun n => testedRegion D W df (δ n) hq (z n) φ L)
      atTop (𝓝 (stressWork D W a s.strain φ)) := by
  have h := directional_work s hd R H hin hb hq hδ ht hc hz he hφ hk (hs.trans hsub) hl hL
  rw [elastic_local hsub hs] at h
  refine h.congr' ?_
  filter_upwards [local_test (U := U) R hq hD hδ ht hφ hk hs hl hL df] with n hn
  exact hn U hsub (z n)

-- claim: P19-t6-7@2
/-- Normalization-explicit version of (6.55). The test has compact support
in any open interior region. The strain is the intrinsic SBD strain from
the displacement limit. Both step conventions give 2μ times the unit
Lamé pairing, with μ from (5.7). The factor 2 here comes from (6.51).
The hypothesis on finite energy is supplied by the evolution below. -/
theorem interior_work [NeZero d] (s : Deformation k U (⇑x)) (hd : d = k+1)
    (R : Material W f K a β) (H : Law f df a β) (hin : 0 < ballInfluence d W)
    (hb : Bornology.IsBounded U) (hD : IsOpen D) (hsub : D ⊆ U) (hq : ‖q‖ = 1)
    (hδ : ∀ n, 0 < δ n) (ht : Tendsto δ atTop (𝓝 0))
    (hc : ∀ n, Horizon.PD (δ n) W f (z n) ≤ C)
    (hz : Tendsto z atTop (𝓝 x)) (he : fractureEnergy s (axes d) a β W < ∞)
    (hφ : ContDiff ℝ 1 φ) (hk : HasCompactSupport φ) (hs : tsupport φ ⊆ D) :
    Tendsto (fun n => testedRegion D W df (δ n) hq (z n) φ (fun _ => 1))
      atTop (𝓝 (stressWork D W a s.strain φ)) ∧
    Tendsto (fun n => testedRegion D W df (δ n) hq (z n) φ radius)
      atTop (𝓝 (stressWork D W a s.strain φ)) := by
  exact ⟨region_work s hd R H hin hb hD hsub hq hδ ht hc hz he hφ hk hs
    measurable_const (fun _ _ => ⟨one_pos,le_rfl⟩),
    region_work s hd R H hin hb hD hsub hq hδ ht hc hz he hφ hk hs
    radius_meas (fun _ hr => ⟨radius_pos _,hr⟩)⟩

#print axioms region_work
#print axioms interior_work

end NonLocalLib.Application.P19.IntegralGeometry
