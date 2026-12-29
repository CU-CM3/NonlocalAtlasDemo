module
public import NonLocalLib.Application.P19InteriorBondWork
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# P19 · The iterated integral with the ball volume as an external factor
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

def angularIntegral (D : Set (Body d)) (W df : ℝ → ℝ) (ε : ℝ)
    (hq : ‖q‖ = 1) (v : SliceField U (Body d)) (φ : Body d → Body d) (L : Body d → ℝ) :=
  (volume.real (ball (0:Body d) 1))⁻¹ * ∫ x in D, ∫ ξ in ball (0:Body d) 1,
    ‖ξ‖ * W ‖ξ‖ * forceAt (longitudinal hq) df ε (zeroOutside v) (ξ,x) *
      longProbe q L ε φ (ξ,x)

theorem region_density (R : Material W f K a β) (hq : ‖q‖ = 1)
    (hi : Integrable (fun y => forceAt (longitudinal hq) df ε (zeroOutside x) y *
      longProbe q L ε φ y) ((bondMeasure d (normalization d) W).prod (volume.restrict D))) :
    angularIntegral D W df ε hq x φ L = testedRegion D W df ε hq x φ L := by
  have hn := normalization_nonneg d
  let := weight_finite d hn R.cap R.bound
  rw [angularIntegral,testedRegion,integral_prod_symm _ hi,← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with z
  rw [bondMeasure,integral_withDensity_eq_integral_toReal_smul (weight_meas _ R.meas)
    (.of_forall fun _ => ENNReal.ofReal_lt_top),← integral_const_mul]
  apply setIntegral_congr_fun measurableSet_ball
  intro ξ hξ
  rw [mem_ball,dist_zero_right] at hξ
  have hh := R.nonneg _ ⟨norm_nonneg _,hξ⟩
  dsimp only
  rw [weight,ENNReal.toReal_ofReal (by positivity),smul_eq_mul,normalization]
  ring

theorem regional_quadratic [NeZero d] (R : Material W f K a β) (H : Law f df a β)
    (hU : IsOpen U) (hb : Bornology.IsBounded U) (hq : ‖q‖ = 1)
    (hδ : ∀ n, 0 < δ n) (hc : ∀ n, Horizon.PD (δ n) W f (z n) ≤ C) (n : ℕ) (D : Set (Body d)) :
    Quadratic ((bondMeasure d (normalization d) W).prod (volume.restrict D))
      (forceAt (longitudinal hq) df (δ n) (zeroOutside (z n))) (4*a*(2*C)) := by
  have hC := (pd_nonnegative R hU hb (hδ 0) (z 0)).trans (hc 0)
  have ha := body_bound H R hU hb hq hδ hC hc
  have hf := quadratic_force (longitudinal hq) H hδ (fun n => zero_meas hU _) ha n
  exact quadratic_mono hf (Measure.prod_mono le_rfl Measure.restrict_le_self)

#print axioms region_density
#print axioms regional_quadratic

end NonLocalLib.Application.P19.IntegralGeometry
