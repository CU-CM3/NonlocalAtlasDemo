module

public import NonLocalLib.Application.P5Moment
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-!
# P5 · A constrained Poincaré estimate for both weights

Mengesha and Du, author manuscript (CiteSeerX edce2c174a15d778f81e675248b3a87d5987726d).
Proposition 2.6, pp. 7–8. The displayed integral uses the second-moment
profile. The seminorm in Section 2.2 uses the original profile. We prove
both estimates at fixed interior, with the dependence on the interior
explicit. No bound uniform as the zero collar collapses is asserted.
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

def PositiveMass (d : ℕ) (ρ : ℝ → ℝ) :=
  ∀ D : ℝ, 0 < D → 0 < volume {z : V d | 0 < ‖z‖ ∧ ‖z‖ < D ∧ 0 < ρ ‖z‖}

def hat (ρ : ℝ → ℝ) (r : ℝ) := r ^ 2 * ρ r

theorem PositiveMass.weighted (hs : PositiveMass d ρ) : PositiveMass d (hat ρ) := by
  intro D hD
  refine lt_of_lt_of_le (hs D hD) (measure_mono ?_)
  rintro z ⟨hz,hl,hp⟩
  exact ⟨hz,hl,mul_pos (sq_pos_of_pos hz) hp⟩

theorem energy_control (hΩ : IsOpen Ω) (hU : MeasurableSet U)
    (hc : IsCompact (closure U)) (hi : closure U ⊆ Ω)
    (hp : ∀ r, 0 ≤ r → 0 ≤ ρ r)
    (hm : LocallyIntegrable (fun z : V d => ‖z‖ ^ 2 * ρ ‖z‖) volume) (hs : PositiveMass d ρ) :
    ∃ C : ℝ, 0 < C ∧ ∀ u : Lp (V d) 2 (fieldMeasure Ω), Confined U u →
      Integrable (squareDensity ρ u) ((fieldMeasure Ω).prod (fieldMeasure Ω)) →
      ‖u‖ ^ 2 ≤ C * energy ρ u := by
  obtain ⟨R,D,hR,hD,hr,hd⟩ := inside_bounds hΩ hc hi
  have hpos := innerMoment_pos hp hm (hs D hD)
  refine ⟨((d:ℝ) * (R+D)^2 + 1) / innerMoment d ρ D, by positivity, ?_⟩
  intro u hu he
  have hl := hu.lower hΩ.measurableSet hU (subset_closure.trans hi) hR.le hr hd hp hm he
  rw [div_mul_eq_mul_div,le_div_iff₀ hpos,mul_comm (‖u‖ ^ 2)]
  rw [← mul_assoc] at hl
  exact hl.trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one)
    (energy_nonneg hp _))

theorem energy_finite (hm : Measurable ρ) (hp : ∀ r, 0 ≤ r → 0 ≤ ρ r)
    (z : EnergySpace Ω ρ) :
    Integrable (squareDensity ρ z.val.fst) ((fieldMeasure Ω).prod (fieldMeasure Ω)) := by
  apply ((energy_inner Ω hm hp).2.1 z.val.fst).mpr
  refine ⟨z.val.snd,z.property,?_⟩
  intro y hy
  exact Lp.ext ((show (y : V d × V d → ℝ) =ᵐ[(fieldMeasure Ω).prod (fieldMeasure Ω)]
    jump (bondCoefficient ρ) z.val.fst from hy).trans
      (show (z.val.snd : V d × V d → ℝ) =ᵐ[(fieldMeasure Ω).prod (fieldMeasure Ω)]
        jump (bondCoefficient ρ) z.val.fst from z.property).symm)

theorem energy_hat_finite (hΩ : IsOpen Ω) (hb : Bornology.IsBounded Ω)
    {u : Lp (V d) 2 (fieldMeasure Ω)}
    (he : Integrable (squareDensity ρ u) ((fieldMeasure Ω).prod (fieldMeasure Ω))) :
    Integrable (squareDensity (hat ρ) u) ((fieldMeasure Ω).prod (fieldMeasure Ω)) := by
  obtain ⟨B,hB,hb⟩ := hb.exists_pos_norm_le
  have heq : squareDensity (hat ρ) u =
      fun p : V d × V d => ‖p.2 - p.1‖ ^ 2 * squareDensity ρ u p := by
    funext p
    simp only [squareDensity,hat,mul_assoc]
  rw [heq]
  apply (he.norm.const_mul ((B+B)^2)).mono'
  · exact (((measurable_snd.sub measurable_fst).norm.pow_const 2).aestronglyMeasurable.mul he.1)
  filter_upwards [endpoints (ae_restrict_mem (μ:=volume) hΩ.measurableSet)] with p h
  rw [norm_mul,Real.norm_of_nonneg (sq_nonneg _)]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _)
    ((norm_sub_le _ _).trans (add_le_add (hb _ h.2) (hb _ h.1))) _) (norm_nonneg _)

-- claim: P5-result-3@1
/-- Proposition 2.6 for a fixed inner set U. Both weights control the squared
L² norm on energy limits of confined fields, including the smooth core closure.
The constants use positive mass within the collar. This does not prove
independence of U in the printed notation C(ρ,Ω). -/
theorem fixed_interior (hΩ : IsOpen Ω) (hb : Bornology.IsBounded Ω)
    (hU : MeasurableSet U) (hc : IsCompact (closure U)) (hi : closure U ⊆ Ω)
    (hme : Measurable ρ) (hp : ∀ r, 0 ≤ r → 0 ≤ ρ r)
    (hm : LocallyIntegrable (fun z : V d => ‖z‖ ^ 2 * ρ ‖z‖) volume) (hs : PositiveMass d ρ) :
    ∃ C B : ℝ, 0 < C ∧ 0 < B ∧ ∀ z : EnergySpace Ω ρ, constrained U z →
      ‖z.val.fst‖ ^ 2 ≤ C * energy ρ z.val.fst ∧
      ‖z.val.fst‖ ^ 2 ≤ B * energy (hat ρ) z.val.fst := by
  obtain ⟨C,hC,h₁⟩ := energy_control hΩ hU hc hi hp hm hs
  obtain ⟨B,hB,h₂⟩ := energy_control hΩ hU hc hi
    (fun r hr => mul_nonneg (sq_nonneg r) (hp r hr))
    (hm.continuous_mul (continuous_norm.pow 2)) hs.weighted
  refine ⟨C,B,hC,hB,?_⟩
  intro z hz
  have he := energy_finite hme hp z
  exact ⟨h₁ _ hz.confined he,h₂ _ hz.confined (energy_hat_finite hΩ hb he)⟩

#print axioms fixed_interior

end NonLocalLib.Application.P5
