module

public import Mathlib.MeasureTheory.Measure.Dirac.Basic
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# G5 · Empirical transport and interior total variation

García Trillos and Slepčev, comparison manuscript
arXiv:1403.6355v3, PDF pp. 12, 19 and 23–25. The Atlas author
copy (PDF pp. 12, 18) could not be rechecked by digest.
These are related models.
-/

public section
namespace NonLocalLib.Application.G5Local
open MeasureTheory Filter Topology Set

variable {X : Type*} [NormedAddCommGroup X]

-- claim: G5-t2-5@1
/-- Deterministic transport from labelled cells, allowing repeated
sample locations. Let ν give equal mass to the finite indices.
A cell assignment of the prescribed masses and radius r around
centers displaced by at most s from their samples gives an exact
pushforward with displacement at most r+s. Random construction
of the cells and their dimension-dependent rates remain separate. -/
theorem from_cells [MeasurableSpace X] {I : Type*} [Fintype I]
    [MeasurableSpace I] [MeasurableSingletonClass I]
    (μ : Measure X) (ν : Measure I) (cell : X → I)
    (center sample : I → X) {r s : ℝ} (hc : Measurable cell)
    (mass : ∀ i, μ {x | cell x = i} = ν {i})
    (rad : ∀ᵐ x ∂μ, dist x (center (cell x)) ≤ r)
    (move : ∀ i, dist (center i) (sample i) ≤ s) :
    MeasurePreserving (sample ∘ cell) μ (Measure.map sample ν) ∧
    ∀ᵐ x ∂μ, dist x (sample (cell x)) ≤ r+s := by
  have hs : Measurable sample := measurable_of_countable _
  have hm : Measure.map cell μ = ν := by
    refine Measure.ext_of_singleton fun i => ?_
    rw [Measure.map_apply hc (measurableSet_singleton i)]
    exact mass i
  constructor
  · exact ⟨hs.comp hc, by rw [← Measure.map_map hs hc, hm]⟩
  · filter_upwards [rad] with x hx
    exact (dist_triangle x (center (cell x)) (sample (cell x))).trans
      (add_le_add hx (move _))

#print axioms from_cells

-- claim: G5-t4-1@1
/-- Smooth-function limit after the change of variables y = x+εz.
Use μ = dx η(z) dz on pairs with x in the domain and extend the
density by zero outside. The finite first kernel moment, directional
derivatives and continuity at a.e. base point yield the square of
the density. The BV relaxation, isotropic angular integral and
boundary compactness do not follow here. -/
theorem interior [NormedSpace ℝ X] [MeasurableSpace X] (μ : Measure (X × X))
    (u ρ : X → ℝ) (D : X × X → ℝ)
    {L M : ℝ} (hl : 0 ≤ L) (hm : 0 ≤ M)
    (lip : ∀ x y, |u x-u y| ≤ L * ‖x-y‖)
    (bound : ∀ x, |ρ x| ≤ M)
    (hc : ∀ᵐ z ∂μ, ContinuousAt ρ z.1)
    (hd : ∀ᵐ z ∂μ, HasDerivAt (fun r : ℝ => u (z.1 + r • z.2)) (D z) 0)
    (hi : Integrable (fun z => ‖z.2‖) μ)
    {ε : ℕ → ℝ} (hp : ∀ n, 0 < ε n) (he : Tendsto ε atTop (𝓝 0)) :
    let W := fun n (z : X × X) => |(ε n)⁻¹ * (u (z.1 + ε n • z.2) - u z.1)| *
      ρ (z.1 + ε n • z.2) * ρ z.1
    (∀ n, AEStronglyMeasurable (W n) μ) →
    Tendsto (fun n => ∫ z, W n z ∂μ) atTop (𝓝 (∫ z, |D z| * ρ z.1 ^ 2 ∂μ)) := by
  intro W hw
  have hz : Tendsto ε atTop (𝓝[>] (0:ℝ)) :=
    tendsto_nhdsWithin_iff.mpr ⟨he, Eventually.of_forall hp⟩
  refine tendsto_integral_of_dominated_convergence
    (fun z => L * ‖z.2‖ * M * M) hw (((hi.const_mul L).mul_const M).mul_const M) ?_ ?_
  · intro n
    refine Eventually.of_forall fun z => ?_
    have h₀ := hp n
    have h := lip (z.1 + ε n • z.2) z.1
    rw [add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_pos h₀] at h
    have hs : |(ε n)⁻¹ * (u (z.1 + ε n • z.2) - u z.1)| ≤ L * ‖z.2‖ := by
      rw [abs_mul, abs_of_pos (inv_pos.mpr h₀), inv_mul_le_iff₀ h₀]
      linarith
    unfold W
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_abs]
    exact mul_le_mul (mul_le_mul hs (bound _) (abs_nonneg _) (by positivity))
      (bound _) (abs_nonneg _) (by positivity)
  · filter_upwards [hc,hd] with z hz₁ hz₂
    have hdir := hz₂.tendsto_slope_zero_right.comp hz
    have ht := he.smul_const z.2
    rw [zero_smul] at ht
    have hs := ht.const_add z.1
    rw [add_zero] at hs
    have h := (hdir.abs.mul (hz₁.tendsto.comp hs)).mul_const (ρ z.1)
    simpa only [W, Function.comp_def, zero_add, zero_smul, add_zero,
      smul_eq_mul, sq, mul_assoc] using h

#print axioms interior

end NonLocalLib.Application.G5Local
