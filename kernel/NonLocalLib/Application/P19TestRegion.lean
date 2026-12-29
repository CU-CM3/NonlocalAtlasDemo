module
public import NonLocalLib.Application.P19DirectionalWork
public import NonLocalLib.Kernel.ProbeTransfer
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# P19 · Shrinking the origins of compact tests to any open interior region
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

def testedRegion (D : Set (Body d)) (W df : ℝ → ℝ) (ε : ℝ) (hq : ‖q‖ = 1)
    (v : SliceField U (Body d)) (φ : Body d → Body d) (L : Body d → ℝ) :=
  ∫ y, forceAt (longitudinal hq) df ε (zeroOutside v) y * longProbe q L ε φ y
    ∂(bondMeasure d (normalization d) W).prod (volume.restrict D)

theorem elastic_local [NeZero d] (hsub : D ⊆ U) (hs : tsupport φ ⊆ D)
    (W : ℝ → ℝ) (a : ℝ) (G : Body d → Body d →L[ℝ] Body d) :
    stressWork U W a G φ = stressWork D W a G φ := by
  let F := fun x => elasticPair (axes d) (G x) (fderiv ℝ φ x)
  have h (A : Set (Body d)) (ha : D ⊆ A) : ∀ᵐ x ∂volume, x ∉ A → F x = 0 := by
    filter_upwards with x hx
    have he : fderiv ℝ φ x = 0 := by
      by_contra hn
      exact hx (ha (hs (tsupport_fderiv_subset ℝ (subset_tsupport _ hn))))
    have hz : strain (0 : Body d →L[ℝ] Body d) = 0 := by simp [strain]
    simp [F,he,elasticPair,dilation,hz]
  have hy : (∫ x in U, F x) = ∫ x in D, F x := by
    rw [setIntegral_eq_integral_of_ae_compl_eq_zero (h U hsub),
      setIntegral_eq_integral_of_ae_compl_eq_zero (h D Subset.rfl)]
  exact congrArg (fun r => 2 * (a * radialMass d W / (d+2:ℝ)) * r) hy

theorem local_test (R : Material W f K a β) (hq : ‖q‖ = 1) (hD : IsOpen D)
    (hδ : ∀ n, 0 < δ n) (ht : Tendsto δ atTop (𝓝 0))
    (hφ : ContDiff ℝ 1 φ) (hk : HasCompactSupport φ) (hs : tsupport φ ⊆ D)
    (hl : Measurable L) (hL : ∀ ξ, radius ξ ≤ 1 → L ξ ∈ Ioc (0:ℝ) 1)
    (df : ℝ → ℝ) :
    ∀ᶠ n in atTop, ∀ S : Set (Body d), D ⊆ S → ∀ v : SliceField U (Body d),
      testedRegion S W df (δ n) hq v φ L = testedRegion D W df (δ n) hq v φ L := by
  let := weight_finite d (normalization_nonneg d) R.cap R.bound
  obtain ⟨M,hT⟩ := long_family hq hD hφ hk hs (radius_ball d (normalization d) W) hl hL hδ ht
  obtain ⟨r,hr,h⟩ := hT.localize 1 one_pos
  filter_upwards [h] with n hn
  intro S hS v
  apply start_local hS
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae hn] with y hy
  intro hx
  have hh : longProbe q L (δ n) φ y = 0 := by simpa [step] using (hy y.2 0 le_rfl hr.le).2 hx
  rw [hh,mul_zero]

#print axioms elastic_local
#print axioms local_test

end NonLocalLib.Application.P19.IntegralGeometry
