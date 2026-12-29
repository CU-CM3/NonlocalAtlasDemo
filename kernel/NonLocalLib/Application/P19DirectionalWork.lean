module
public import NonLocalLib.Application.P19StressBudget
public import NonLocalLib.Kernel.LongBilinear
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# P19 · From a bounded family of horizon energies to the longitudinal work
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

def p19Test (U : Set (Body d)) (W df : ℝ → ℝ) (ε : ℝ) (h : ‖q‖ = 1)
    (v : SliceField U (Body d)) (ψ : Pair d → ℝ) :=
  ∫ y, forceAt (longitudinal h) df ε (zeroOutside v) y * ψ y
    ∂(bondMeasure d (normalization d) W).prod (volume.restrict U)

def stressWork (U : Set (Body d)) (W : ℝ → ℝ) (a : ℝ)
    (G : Body d → Body d →L[ℝ] Body d) (φ : Body d → Body d) :=
  2 * (a * radialMass d W / (d+2:ℝ)) *
    ∫ x in U, elasticPair (axes d) (G x) (fderiv ℝ φ x)

theorem directional_work [NeZero d] (s : Deformation k U (⇑x)) (hd : d = k+1)
    (R : Material W f K a β) (H : Law f df a β) (hin : 0 < ballInfluence d W)
    (hb : Bornology.IsBounded U) (hq : ‖q‖ = 1)
    (hδ : ∀ n, 0 < δ n) (ht : Tendsto δ atTop (𝓝 0))
    (hc : ∀ n, Horizon.PD (δ n) W f (z n) ≤ C)
    (hz : Tendsto z atTop (𝓝 x)) (he : fractureEnergy s (axes d) a β W < ∞)
    (hφ : ContDiff ℝ 1 φ) (hk : HasCompactSupport φ) (hs : tsupport φ ⊆ U)
    (hl : Measurable L) (hL : ∀ ξ, radius ξ ≤ 1 → L ξ ∈ Ioc (0:ℝ) 1) :
    Tendsto (fun n => p19Test U W df (δ n) hq (z n) (longProbe q L (δ n) φ))
      atTop (𝓝 (stressWork U W a s.strain φ)) := by
  let : IsFiniteMeasure (volume.restrict U) :=
    isFiniteMeasure_restrict.mpr hb.measure_lt_top.ne
  have hU := s.domain
  have hC := (pd_nonnegative R hU hb (hδ 0) (z 0)).trans (hc 0)
  have hr := (positive_moment_iff R.meas R.nonneg R.bound).mpr hin
  have hn := normalization_nonneg d
  let := weight_finite d hn R.cap R.bound
  have hg := s.rate_mem hq R hr he
  have hbc := body_bound H R hU hb hq hδ hC hc
  have hr' := radius_ball d (normalization d) W
  have hi := inverse_radius d R.meas hn R.cap (fun t h => ⟨R.nonneg t h,R.bound t h⟩)
  obtain ⟨M,hM⟩ := long_family hq hU hφ hk hs hr' hl hL hδ ht
  have hw := stress_limit (longitudinal hq) H hδ (fun n => zero_meas hU _) hbc hr' hi
    (zero_meas hU x) ht (fun n => ((zero_integrable hU (z n)).sub (zero_integrable hU x)).norm)
    (zero_l1 hU hz) hg (fun l h₁ h₂ => s.secant hd hb hq h₁ h₂ _ _ hg) hU.measurableSet hM
  have ho := omega_pos d
  have ha : normalization d * (omega d * radialMass d W) / (d+2:ℝ) =
      radialMass d W / (d+2:ℝ) := by
    rw [normalization,omega_eq (finrank_euclideanSpace_fin ..)]
    field_simp
  rw [long_bilinear (axes d) R.meas R.nonneg R.bound hr hn hq
    (long_multiply hq hφ hk hg),ha,← mul_assoc,show 2*a*(radialMass d W/(d+2:ℝ)) =
      2*(a*radialMass d W/(d+2:ℝ)) by ring] at hw
  exact hw

#print axioms directional_work

end NonLocalLib.Application.P19.IntegralGeometry
