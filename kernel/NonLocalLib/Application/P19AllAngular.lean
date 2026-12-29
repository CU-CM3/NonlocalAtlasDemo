module
public import NonLocalLib.Application.P19RegionDensity
public import NonLocalLib.Kernel.QuadraticTest
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# P19 · Uniform work on compact interior probes and exact iterated integration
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

theorem uniform_angular [NeZero d] (R : Material W f K a β) (H : Law f df a β)
    (hU : IsOpen U) (hb : Bornology.IsBounded U)
    (hD : IsOpen D) (hsu : D ⊆ U) (hq : ‖q‖ = 1)
    (hδ : ∀ n, 0 < δ n) (ht : Tendsto δ atTop (𝓝 0))
    (hφ : ContDiff ℝ 1 φ) (hk : HasCompactSupport φ) (hs : tsupport φ ⊆ D)
    (hl : Measurable L) (hL : ∀ ξ, radius ξ ≤ 1 → L ξ ∈ Ioc (0:ℝ) 1) (C : ℝ) :
    ∃ A : ℝ, ∀ z : ℕ → SliceField U (Body d),
      (∀ n, Horizon.PD (δ n) W f (z n) ≤ C) → ∀ n,
        angularIntegral D W df (δ n) hq (z n) φ L = testedRegion D W df (δ n) hq (z n) φ L ∧
        |angularIntegral D W df (δ n) hq (z n) φ L| ≤ A := by
  let : IsFiniteMeasure (volume.restrict D) :=
    isFiniteMeasure_restrict.mpr (hb.subset hsu).measure_lt_top.ne
  let := weight_finite d (normalization_nonneg d) R.cap R.bound
  obtain ⟨M,hT⟩ := long_family hq hD hφ hk hs (radius_ball d (normalization d) W) hl hL hδ ht
  refine ⟨4*a*(2*C) +
    ((bondMeasure d (normalization d) W).prod (volume.restrict D)).real univ * M^2,?_⟩
  intro z hc n
  obtain ⟨hi,hb'⟩ := (regional_quadratic R H hU hb hq hδ hc n D).test (hT.meas n) (hT.bound n)
  have he := region_density R hq hi
  exact ⟨he,by rw [he]; exact hb'⟩

def workAtAllTimes (D : Set (Body d)) (W df : ℝ → ℝ) (a T : ℝ) (δ : ℕ → ℝ)
    (hq : ‖q‖ = 1) (X : ℕ → ℝ → SliceField U (Body d))
    (G : ℝ → Body d → Body d →L[ℝ] Body d) (φ : Body d → Body d) (L : Body d → ℝ) :=
  (∃ A, ∀ n, ∀ t ∈ Icc 0 T, |angularIntegral D W df (δ n) hq (X n t) φ L| ≤ A) ∧
  ∀ t ∈ Icc 0 T, Tendsto (fun n => angularIntegral D W df (δ n) hq (X n t) φ L)
    atTop (𝓝 (stressWork D W a (G t) φ))

theorem all_angular [NeZero d] (hd : d = k+1)
    (R : Material W f K a β) (H : Law f df a β) (hin : 0 < ballInfluence d W)
    (hU : IsOpen U) (hb : Bornology.IsBounded U)
    (hD : IsOpen D) (hsu : D ⊆ U) (hq : ‖q‖ = 1)
    (hδ : ∀ n, 0 < δ n) (ht : Tendsto δ atTop (𝓝 0))
    (hc : ∀ n, ∀ t ∈ Icc 0 T, Horizon.PD (δ n) W f (X n t) ≤ C)
    (hy : ∀ t ∈ Icc 0 T, Tendsto (fun n => X n t) atTop (𝓝 (y t)))
    {G : ℝ → Body d → Body d →L[ℝ] Body d}
    (hg : ∀ t ∈ Icc 0 T, ∃ s : Deformation k U (⇑(y t)),
      fractureEnergy s (axes d) a β W < ∞ ∧ G t = s.strain)
    (hφ : ContDiff ℝ 1 φ) (hk : HasCompactSupport φ) (hs : tsupport φ ⊆ D)
    (hl : Measurable L) (hL : ∀ ξ, radius ξ ≤ 1 → L ξ ∈ Ioc (0:ℝ) 1) :
    workAtAllTimes D W df a T δ hq X G φ L := by
  obtain ⟨A,hA⟩ := uniform_angular R H hU hb hD hsu hq hδ ht hφ hk hs hl hL C
  have h (t) (h : t ∈ Icc 0 T) := hA (fun n => X n t) (fun n => hc n t h)
  refine ⟨⟨A,fun n t ht => (h t ht n).2⟩,?_⟩
  intro t ht'
  obtain ⟨s,he,hg'⟩ := hg t ht'
  rw [hg']
  exact (region_work s hd R H hin hb hD hsu hq hδ ht (z := fun n => X n t)
    (fun n => hc n t ht') (hy t ht') he hφ hk hs hl hL).congr'
    (.of_forall fun n => (h t ht' n).1.symm)

#print axioms uniform_angular
#print axioms all_angular

end NonLocalLib.Application.P19.IntegralGeometry
