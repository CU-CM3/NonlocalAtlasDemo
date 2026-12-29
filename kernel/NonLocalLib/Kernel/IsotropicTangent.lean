module
public import NonLocalLib.Kernel.ProbeFamily
public import NonLocalLib.Kernel.SliceAngularField
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Isotropic test pairing and the physical integral with the radial density
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Kernel.BondPassage
open MeasureTheory Filter Topology Set Metric
open scoped ENNReal NNReal RealInnerProductSpace
open NonLocalLib.Kernel.SliceLimit
variable {f p J : ℝ → ℝ} {a b s t r C B K M ε η : ℝ} {m : ℕ}
variable {d : ℕ} {U : Set (Body d)} {δ : ℕ → ℝ}
  {q x ξ : Body d} {G : Body d → Body d} {w : Body d → ℝ}
  {μ : Measure (Body d)}
variable {φ : Body d → ℝ} {L : Body d → ℝ}

theorem isotropic_tangent [NeZero d] (hj : Measurable J) (hK : 0 ≤ K)
    (hJ : ∀ r ∈ Ico (0:ℝ) 1, J r ∈ Icc 0 K)
    (hq : ‖q‖ = 1) (hg : MemLp G 2 (volume.restrict U))
    {D : Body d → Body d} (hd : MemLp D 2 (volume.restrict U)) :
    (∫ y, along q G y * along q D y ∂(bondMeasure d 1 J).prod (volume.restrict U)) =
      volume.real (ball (0:Body d) 1) * radialMass d J * ∫ x in U, ⟪G x,D x⟫ := by
  let ν := bondMeasure d 1 J
  let : IsFiniteMeasure ν := weight_finite d zero_le_one hK fun r hr => (hJ r hr).2
  have hi : Integrable (fun y => along q G y * along q D y)
      ((bondMeasure d 1 J).prod (volume.restrict U)) := (along_mem (μ := ν) hg hq).integrable_mul (along_mem hd hq)
  rw [integral_prod_symm _ hi,← integral_const_mul]
  exact integral_congr_ae (.of_forall fun x => bond_angular_product hj hK hJ hq (G x) (D x))

def tested (U : Set (Body d)) (J p : ℝ → ℝ) (ε : ℝ) (w : Body d → ℝ) (W : Pair d → ℝ) :=
  ∫ x in U, ∫ ξ in ball (0:Body d) 1,
    ‖ξ‖ * J ‖ξ‖ * forceAt (transverse d) p ε w (ξ,x) * W (ξ,x)

theorem density_pair (hj : Measurable J) (hK : 0 ≤ K)
    (hJ : ∀ r ∈ Ico (0:ℝ) 1, J r ∈ Icc 0 K) {W : Pair d → ℝ}
    (hi : Integrable (fun y => forceAt (transverse d) p ε w y * W y)
      ((bondMeasure d 1 J).prod (volume.restrict U))) :
    tested U J p ε w W =
    ∫ y, forceAt (transverse d) p ε w y * W y ∂(bondMeasure d 1 J).prod (volume.restrict U) := by
  let : IsFiniteMeasure (bondMeasure d 1 J) :=
    weight_finite d zero_le_one hK fun r hr => (hJ r hr).2
  rw [tested,integral_prod_symm _ hi]
  apply integral_congr_ae
  filter_upwards with x
  rw [bondMeasure,integral_withDensity_eq_integral_toReal_smul (weight_meas _ hj)
    (.of_forall fun _ => ENNReal.ofReal_lt_top)]
  apply setIntegral_congr_fun measurableSet_ball
  intro ξ hξ
  rw [mem_ball,dist_zero_right] at hξ
  have hn := (hJ _ ⟨norm_nonneg _,hξ⟩).1
  dsimp only
  rw [weight,ENNReal.toReal_ofReal (by positivity),smul_eq_mul]
  ring

#print axioms isotropic_tangent
#print axioms density_pair

end NonLocalLib.Kernel.BondPassage
