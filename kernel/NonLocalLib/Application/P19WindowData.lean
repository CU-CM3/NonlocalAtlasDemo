module
public import NonLocalLib.Kernel.SliceFieldLimit
public import NonLocalLib.Application.P19Slicing
public import NonLocalLib.Application.P19HorizonNormalization
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Geometric and constitutive data for two observation regions
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.P19Slicing
open scoped RealInnerProductSpace
open MeasureTheory Filter Topology Set Metric NonLocalLib.Kernel.SliceLimit
open scoped ENNReal
open NonLocalLib.Application.P19

variable {d : ℕ} {q : Body d} {U O : Set (Body d)}
variable {f J : ℝ → ℝ} {a b M K ε : ℝ} {δ : ℕ → ℝ}
variable {x : SliceField U (Body d)} {w : Body d → Body d}

/-- The scale limits at zero and infinity, together with the radial
weight. The open unit ball is used throughout. -/
structure Material (J f : ℝ → ℝ) (K a b : ℝ) : Prop where
  cap : 0 ≤ K
  meas : Measurable J
  bound : ∀ t ∈ Ico (0:ℝ) 1, J t ≤ K
  nonneg : ∀ t ∈ Ico (0:ℝ) 1, 0 ≤ J t
  concave : ConcaveOn ℝ (Ici 0) f
  positive : ∀ t : ℝ, 0 < t → 0 < f t
  continuous : ContinuousOn f (Ici 0)
  initial : 0 < a
  start : Tendsto (fun t => f t/t) (𝓝[>] (0:ℝ)) (𝓝 a)
  stop : Tendsto f atTop (𝓝 b)

theorem Material.cohesive (L : Material J f K a b) : Horizon.Cohesive f :=
  ⟨L.concave,L.positive,L.continuous _ le_rfl,⟨_,L.start⟩,⟨_,L.stop⟩⟩

theorem Material.profile (L : Material J f K a b) : Potential (extend f) a b :=
  extended L.concave L.continuous L.initial L.start L.stop

theorem Material.influence (L : Material J f K a b) (d : ℕ) : Horizon.Influence d J := by
  refine ⟨(L.meas.comp measurable_id.norm).aemeasurable, K,?_⟩
  unfold Horizon.disk
  filter_upwards [ae_restrict_mem measurableSet_ball] with ξ hξ
  have h : ‖ξ‖ ∈ Ico (0:ℝ) 1 := ⟨norm_nonneg _,mem_ball_zero_iff.mp hξ⟩
  exact ⟨L.nonneg _ h,L.bound _ h⟩

def price (hq : ‖q‖ = 1) (U : Set (Body d)) (J : ℝ → ℝ) (a b : ℝ)
    (w : Body d → Body d) :=
  (longitudinal hq).insideCost (bondMeasure d (normalization d) J) (direction q) U a b w

def centerPrice (hq : ‖q‖ = 1) (U O : Set (Body d)) (J : ℝ → ℝ) (a b : ℝ)
    (w : Body d → Body d) := (price hq O J a b w + price hq U J a b w) / 2

theorem Material.density (L : Material J f K a b) (hq : ‖q‖ = 1) (he : 0 < ε)
    (v : Body d → Body d) {ξ : Body d} (hξ : ξ ∈ ball (0:Body d) 1) (y : Body d) :
    (longitudinal hq).density (normalization d) J (extend f) ε v (ξ,y) =
    ENNReal.ofReal (J ‖ξ‖) * (ENNReal.ofReal (ε * Horizon.omega d))⁻¹ *
      ENNReal.ofReal (Horizon.fee ε f v ξ y) := by
  have hj := L.nonneg ‖ξ‖ ⟨norm_nonneg _,mem_ball_zero_iff.mp hξ⟩
  have hω := Horizon.omega_pos d
  have heq : normalization d = (Horizon.omega d)⁻¹ := rfl
  simp only [Projection.density,longitudinal_increment,NonLocalLib.Kernel.SliceLimit.extend,heq]
  rw [max_eq_right (show 0 ≤ ⟪v (y+ε • ξ) - v y,direction q ξ⟫ ^ 2 / (ε * ‖ξ‖) by positivity)]
  have hh : ⟪v (y+ε • ξ) - v y, direction q ξ⟫ =
      NonLocalLib.Application.P19.axial ε v (ξ,y) := by
    by_cases h : ξ = 0
    · simp [h,axial,jump]
    simp only [direction,h,ite_false,axial,jump]
  rw [hh,← ENNReal.ofReal_inv_of_pos (by positivity),
    ← ENNReal.ofReal_mul hj,← ENNReal.ofReal_mul (by positivity)]
  unfold Horizon.fee bondCost
  congr 1
  ring

#print axioms Material.cohesive
#print axioms Material.profile
#print axioms Material.influence
#print axioms Material.density

end NonLocalLib.Application.P19Slicing
