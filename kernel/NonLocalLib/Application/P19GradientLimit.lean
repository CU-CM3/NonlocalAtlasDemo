module
public import NonLocalLib.Application.P19GradientWork
public import NonLocalLib.Application.P19InteriorBondWork
public import NonLocalLib.Kernel.LongBudget
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# P19 · Uniform testing and the limit of the actual L² acceleration term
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

theorem gradient_budget (dim : 2 ≤ d) (R : Material W f K a β) (H : Law f df a β)
    (hp : ∀ r, p.value r = f (r^2)) (hU : IsOpen U) (hb : Bornology.IsBounded U)
    (hq : ‖q‖ = 1) (hJ : ∀ n, (g n).J = W)
    (hC : 0 ≤ C) (hc : ∀ n, Horizon.PD (g n).ε W f (z n) ≤ C)
    (hφ : ContDiff ℝ 1 φ) (hs : tsupport φ ⊆ U) (hM : ∀ y, ‖fderiv ℝ φ y‖ ≤ M)
    (hv : ⇑x =ᵐ[volume.restrict U] φ) (n : ℕ) :
    |⟪Cohesive.gradient dim (g n) hU.measurableSet p (z n),x⟫| ≤
      4*a*(2*C) + 2*(∫ y, insideCost U M y ∂(bondMeasure d (normalization d) W).prod volume) := by
  let := weight_finite d (normalization_nonneg d) R.cap R.bound
  let : IsFiniteMeasure (volume.restrict U) := isFiniteMeasure_restrict.mpr hb.measure_lt_top.ne
  have ha := body_bound H R hU hb hq (fun n => (g n).radius) hC hc
  have hf := quadratic_force (longitudinal hq) H (fun n => (g n).radius)
    (fun n => zero_meas hU _) ha n
  have h := long_test_budget hU.measurableSet hq hφ hs hM (g n).radius hf univ
  have ht := chord_congr (longitudinal hq) (μ := bondMeasure d (normalization d) W)
    (test_zero x hU hs hv) univ (g n).ε
  rw [Measure.restrict_univ] at ht h
  rw [gradient_reference dim H hp _ hU hq,hJ n]
  refine le_trans (le_of_eq (congrArg abs (integral_congr_ae ?_))) h
  filter_upwards [ht] with y hy
  rw [hy]

theorem gradient_limit [NeZero d] (dim : 2 ≤ d) (s : Deformation k U (⇑x)) (hd : d = k+1)
    (R : Material W f K a β) (H : Law f df a β) (hin : 0 < ballInfluence d W)
    (hp : ∀ r, p.value r = f (r^2)) (hU : IsOpen U) (hb : Bornology.IsBounded U)
    (hD : IsOpen D) (hsub : D ⊆ U) (hq : ‖q‖ = 1)
    (hJ : ∀ n, (g n).J = W) (ht : Tendsto (fun n => (g n).ε) atTop (𝓝 0))
    (hc : ∀ n, Horizon.PD (g n).ε W f (z n) ≤ C)
    (hz : Tendsto z atTop (𝓝 x)) (he : fractureEnergy s (axes d) a β W < ∞)
    (hφ : ContDiff ℝ 1 φ) (hk : HasCompactSupport φ) (hs : tsupport φ ⊆ D)
    {v : SliceField U (Body d)} (hv : ⇑v =ᵐ[volume.restrict U] φ) :
    Tendsto (fun n => ⟪Cohesive.gradient dim (g n) hU.measurableSet p (z n),v⟫)
      atTop (𝓝 (stressWork D W a s.strain φ)) := by
  have hδ := fun n => (g n).radius
  have h := (interior_work s hd R H hin hb hD hsub hq hδ ht hc hz he hφ hk hs).2
  refine h.congr' ?_
  filter_upwards [local_test (U := U) R hq hD hδ ht hφ hk hs radius_meas
    (fun _ hr => ⟨radius_pos _,hr⟩) df] with n hn
  rw [gradient_probe dim H hp _ hU hq _ _ (hs.trans hsub) hv,hJ n]
  exact (hn univ (subset_univ _) _).symm

#print axioms gradient_budget
#print axioms gradient_limit

end NonLocalLib.Application.P19.IntegralGeometry
