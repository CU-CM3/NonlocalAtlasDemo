module

public import NonLocalLib.Application.C7InteriorFrequencies
public import NonLocalLib.Application.E6ContinueEnergy
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# C7 · Remove the radial truncation and recover the calibrated multiplier
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.C7.Interior
open MeasureTheory Filter Topology Set Metric
open Real
open scoped ENNReal NNReal Classical BigOperators

open scoped RealInnerProductSpace
open C9 C9.Dirichlet E6Continue.Spectral

variable {n : ℕ} {s b : ℝ}
local notation "X" => C9.Space n

open C7Weighted C7Tails

variable [NeZero n]


def annulus (s : ℝ) (m : ℕ) (z : X) := tail s (1/((m:ℝ)+1)) z

theorem annulus_weight (hs : 0 < s) (hl : s < 1) (m : ℕ) :
    Weight s (annulus (n := n) s m) := by
  refine ⟨tail_meas _ _,tail_integrable hs hl (by positivity),tail_nonneg _ _,?_⟩
  intro z
  unfold annulus tail
  split
  · exact le_rfl
  exact radial_nonneg _ _

theorem calibrated_radial (hs : 0 < s) (hl : s < 1) (ξ : X) :
    coefficient X (2*s) * (∫ z, radial s z * phase z ξ) = order (2*s) ξ := by
  have h : ∀ z : X, radial s z =
      E12Energy.radial (E6Conservation.exponent X (2*s)) z := by
    intro z
    unfold radial power E12Energy.radial E6Conservation.exponent
    rw [Real.rpow_neg (norm_nonneg _),one_div]
  simp_rw [h]
  exact calibrated ⟨by linarith,by linarith⟩ ξ

theorem uncut_symbol (hs : 0 < s) (hl : s < 1) (ξ : X) :
    Integrable (fun z => radial s z * phase z ξ) := by
  by_cases hx : ξ = 0
  · simp [hx,phase]
  apply Integrable.of_integral_ne_zero
  intro he
  have hg := calibrated_radial hs hl ξ
  rw [he,mul_zero] at hg
  have ht : 0 < order (2*s) ξ := by unfold order; positivity
  exact ht.ne hg

theorem mark_tendsto (hs : 0 < s) (hl : s < 1) (ξ : X) :
    Tendsto (fun m : ℕ => coefficient X (2*s) * mark (annulus s m) ξ)
      atTop (𝓝 (order (2*s) ξ)) := by
  rw [← calibrated_radial hs hl ξ]
  apply tendsto_const_nhds.mul
  have hp : Measurable (fun z : X => phase z ξ) :=
    ((((continuous_subtypeVal.comp (continuous_fourierChar.comp
      (continuous_id.inner (continuous_const (y := ξ))))).sub
        (continuous_const (y := (1:ℂ)))).norm).pow 2).measurable
  unfold mark
  apply tendsto_integral_of_dominated_convergence (F := fun m (z : X) => annulus s m z * phase z ξ)
    (fun z => radial s z * phase z ξ) (fun m =>
    ((annulus_weight (n := n) hs hl m).meas.mul hp).aestronglyMeasurable) (uncut_symbol hs hl ξ)
  · intro m
    filter_upwards with z
    have h := annulus_weight (n := n) hs hl m
    rw [Real.norm_of_nonneg (mul_nonneg (h.nn z) (show 0 ≤ phase z ξ from sq_nonneg _))]
    exact mul_le_mul_of_nonneg_right (h.upper z) (sq_nonneg _)
  filter_upwards with z
  by_cases hz : z = 0
  · simp [hz,phase]
  apply tendsto_const_nhds.congr'
  filter_upwards [tendsto_one_div_add_atTop_nhds_zero_nat.eventually
    (gt_mem_nhds (norm_pos_iff.mpr hz))] with m hm
  unfold annulus tail
  rw [ite_eq_left (le_of_lt hm)]

def energyDensity (t : ℝ) (U : VectorField n) (ξ : X) := order t ξ^2 * density U ξ

theorem limit_bound (hs : 0 < s) (hl : s < 1) (U : VectorField n) {D : ℝ}
    (hD : ∀ g : X → ℝ, Weight s g → ‖op g U‖ ≤ D) :
    Integrable (energyDensity (2*s) U) ∧
      (∫ ξ, energyDensity (2*s) U ξ) ≤ (coefficient X (2*s) * D)^2 := by
  let c := coefficient X (2*s)
  let F (m : ℕ) (ξ : X) := (c * mark (annulus s m) ξ)^2 * density U ξ
  have h (m : ℕ) : Integrable (F m) ∧ (∫ ξ, F m ξ) ≤ (c*D)^2 := by
    have G := annulus_weight (n := n) hs hl m
    obtain ⟨hi,he⟩ := G.spectral_sq U
    unfold F
    simp_rw [mul_pow,mul_assoc]
    refine ⟨hi.const_mul _,?_⟩
    rw [integral_const_mul,← he]
    exact mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (norm_nonneg _) (hD _ G) 2) (sq_nonneg _)
  refine E6Continue.bounded_ae (f := F) (K := fun _ => (c*D)^2) (fun m => (h m).1)
    (fun m ξ => mul_nonneg (sq_nonneg _) (density_nn _ _)) (fun m => (h m).2)
    tendsto_const_nhds ?_ ?_
  · exact (show Measurable (fun ξ : X => order (2*s) ξ^2) by unfold order; fun_prop).mul
      (density_meas U)
  exact Eventually.of_forall fun ξ => ((mark_tendsto hs hl ξ).pow 2).mul tendsto_const_nhds

#print axioms limit_bound

end NonLocalLib.Application.C7.Interior
