module

public import NonLocalLib.Application.H3FifthGenerator

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# H3 · Absolute integrability of the transformed weak equation
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.H3Fifth

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ENNReal
variable {Ω W I : Type*} [MeasurableSpace Ω] [MeasurableSpace W]
    {P : Measure Ω} {Q : Measure W} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    {β c t s r x u v δ ε : ℝ}
open Real
namespace Kinetic
variable {g : ℝ → ℝ} {κ a y : ℝ} {z : ℂ}

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} [SFinite μ]
    {p : ℝ → X → ℝ} {φ : X → ℂ}
variable [AddCommGroup X] [MeasurableAdd₂ X] [MeasurableNeg X] [μ.IsAddRightInvariant]
    {k : X →+ ℝ} {f : X → ℝ}

def observation (μ : Measure X) (φ : X → ℂ) (u : ℝ → X → ℝ) (t : ℝ) :=
  spectral μ φ (u t)

def applied (μ : Measure X) (p : ℝ → X → ℝ) (φ : X → ℂ) (u : ℝ → X → ℝ) (t : ℝ) :=
  generator μ p φ (u t)

def LaplaceIntegrable (s : ℝ) (u : ℝ → ℂ) :=
  Integrable (fun t => (exp (-s*t) : ℂ)*u t) ray

theorem origin_integrable (hb : β < 1) (hs : 0 < s) :
    Integrable (fun t => exp (-s*t)*origin β t) ray := by
  by_contra hn
  have he := origin_transform hb hs
  rw [integral_undef hn] at he
  exact (Real.rpow_pos_of_pos hs (β-1)).ne he

omit [AddCommGroup X] [MeasurableAdd₂ X] [MeasurableNeg X] [μ.IsAddRightInvariant] in
theorem Stable.transformed_density (h : Stable g β κ) (d : Densities μ p)
    (m : Mode μ p φ z) (hs : 0 < s) :
    LaplaceIntegrable s (observation μ φ (density g β p)) ∧
      laplace s (observation μ φ (density g β p)) = laplace s (amplitude g β z) := by
  have hi := (h.mode_integrable hs (m.nonneg d)).integral_prod_left
  constructor
  · apply hi.congr
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    rw [observation,h.frequency_identity ht d m,amplitude,← integral_const_mul]
    simp only [Function.uncurry_apply_pair,mode,Complex.ofReal_mul,mul_assoc]
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  rw [observation,h.frequency_identity ht d m]

theorem Stable.transformed_generator (h : Stable g β κ) (d : Densities μ p)
    (m : Mode μ p (wave k) z) (hs : 0 < s) :
    LaplaceIntegrable s (applied μ p (wave k) (density g β p)) ∧
      laplace s (applied μ p (wave k) (density g β p)) = -z*laplace s (amplitude g β z) := by
  obtain ⟨hi,he⟩ := h.transformed_density d m hs
  have h₁ : (fun t => (exp (-s*t) : ℂ)*applied μ p (wave k) (density g β p) t) =ᵐ[ray]
      (fun t => -z*((exp (-s*t) : ℂ)*observation μ (wave k) (density g β p) t)) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    rw [applied,m.generator d (d.density_measurable h t) (h.density_mass ht d).2.1,
      observation,mul_left_comm]
  refine ⟨(Integrable.const_mul hi (-z)).congr h₁.symm,?_⟩
  rw [← he,laplace,laplace,integral_congr_ae h₁,integral_const_mul]

#print axioms Stable.transformed_generator

end Kinetic

end NonLocalLib.Application.H3Fifth
