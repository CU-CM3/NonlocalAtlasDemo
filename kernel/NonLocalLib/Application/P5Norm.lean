module

public import NonLocalLib.Application.P5ProjectedControl
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-!
# P5 · The integrable case and the constrained seminorm

Mengesha and Du, author manuscript (CiteSeerX edce2c174a15d778f81e675248b3a87d5987726d).
Lemma 2.7, pp. 8–9. The two sides of norm equivalence use different
information: the finite mass on the whole domain and the projected
Poincaré inequality at a fixed interior. The constants need not be uniform
over interiors.
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.P5

open MeasureTheory Set Filter Topology
open scoped RealInnerProductSpace ENNReal
open NonLocalLib.Kernel NonLocalLib.Kernel.JumpSpace NonLocalLib.Kernel.BondHistory

variable {d : ℕ} {ρ : ℝ → ℝ} {Ω : Set (V d)}

open RadialMoment Metric
variable {U : Set (V d)} {R D : ℝ}

theorem profile_integrable (hL : LocallyIntegrable (profile (d:=d) ρ) volume)
    (hK : HasCompactSupport (profile (d:=d) ρ)) :
    Integrable (profile (d:=d) ρ) volume :=
  (integrableOn_iff_integrable_of_support_subset (subset_tsupport _)).mp
    (hL.integrableOn_isCompact hK.isCompact)

theorem integrable_bound (Ω : Set (V d)) (hm : Measurable ρ)
    (hp : ∀ r, 0 ≤ r → 0 ≤ ρ r) (hi : Integrable (profile (d:=d) ρ) volume)
    (u : Lp (V d) 2 (fieldMeasure Ω)) :
    Integrable (squareDensity ρ u) ((fieldMeasure Ω).prod (fieldMeasure Ω)) ∧
    energy ρ u ≤ 4 * (∫ z : V d, profile ρ z) * ‖u‖ ^ 2 := by
  obtain ⟨hu,hb⟩ := integrableKernel Ω ρ hp hm hi u
  have he : (fun p => jump (bondCoefficient ρ) u p ^ 2) = squareDensity ρ u := by
    funext p
    exact square_jump (w:=radial ρ) (e:=projection) (fun _ _ => hp _ (norm_nonneg _)) u p
  have h := hu.integrable_sq
  rw [he] at h
  refine ⟨h,?_⟩
  unfold energy
  rw [← he]
  exact hb

-- claim: P5-result-4@1
/-- Lemma 2.7. For a measurable representative with the stated local
integrability and compact support, all L² fields have finite energy and
unique graph representatives. The energy seminorm is equivalent to the L²
norm on the fixed constrained space. Positive small-ball mass is expressed
using the essential support away from the origin. -/
theorem integrable_equivalence (hΩ : IsOpen Ω)
    (hU : MeasurableSet U) (hc : IsCompact (closure U)) (hi : closure U ⊆ Ω)
    (hme : Measurable ρ) (hp : ∀ r, 0 ≤ r → 0 ≤ ρ r)
    (hL : LocallyIntegrable (profile (d:=d) ρ) volume)
    (hK : HasCompactSupport (profile (d:=d) ρ)) (hs : PositiveMass d ρ) :
    (∀ u : Lp (V d) 2 (fieldMeasure Ω),
      Integrable (squareDensity ρ u) ((fieldMeasure Ω).prod (fieldMeasure Ω)) ∧
      ∃! q : Lp ℝ 2 ((fieldMeasure Ω).prod (fieldMeasure Ω)),
        WithLp.toLp 2 (u,q) ∈ EnergySpace Ω ρ) ∧
    ∃ c C : ℝ, 0 < c ∧ c ≤ C ∧ ∀ z : EnergySpace Ω ρ, constrained U z →
      c * ‖z.val.fst‖ ≤ √(energy ρ z.val.fst) ∧ √(energy ρ z.val.fst) ≤ C * ‖z.val.fst‖ := by
  have hI := profile_integrable hL hK
  have hb := integrable_bound Ω hme hp hI
  refine ⟨fun u => ⟨(hb u).1,((energy_inner Ω hme hp).2.1 u).mp (hb u).1⟩,?_⟩
  obtain ⟨B,hB,hb'⟩ := energy_control hΩ hU hc hi hp (hL.continuous_mul (continuous_norm.pow 2)) hs
  let M := 4 * ∫ z : V d, profile ρ z
  have hn : 0 ≤ M := mul_nonneg (by norm_num) (integral_nonneg fun _ => hp _ (norm_nonneg _))
  have hpos := Real.sqrt_pos_of_pos hB
  refine ⟨(√B)⁻¹,max ((√B)⁻¹) (√M),inv_pos.mpr hpos,le_max_left _ _,?_⟩
  intro z hz
  obtain ⟨he,hup⟩ := hb z.val.fst
  have hlo := Real.sqrt_le_sqrt (hb' z.val.fst hz.confined he)
  rw [Real.sqrt_sq (norm_nonneg _),Real.sqrt_mul hB.le] at hlo
  have hu : √(energy ρ z.val.fst) ≤ √(M * ‖z.val.fst‖ ^ 2) := Real.sqrt_le_sqrt hup
  rw [Real.sqrt_mul hn,Real.sqrt_sq (norm_nonneg _)] at hu
  exact ⟨(inv_mul_le_iff₀ hpos).mpr hlo,hu.trans (mul_le_mul_of_nonneg_right
    (le_max_right _ _) (norm_nonneg _))⟩

#print axioms integrable_equivalence

end NonLocalLib.Application.P5
