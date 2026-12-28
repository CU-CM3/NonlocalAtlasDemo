module

public import NonLocalLib.Application.H3FifthTheorem43

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# H3 · From a candidate centered operator law to its Fourier modulus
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

open Function
variable {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E]
    [SecondCountableTopology E] {A : Ω → ℝ → E} {k : E →+ ℝ} {μ : Measure E}
    {p : ℝ → E → ℝ}
open NonLocalLib.Kernel.InverseClock NonLocalLib.Kernel.RandomTime Orbit
variable {U : W → ℝ → ℝ}
variable {V : Type*} {χ : V → (E →+ ℝ)} {ψ : V → ℂ}
variable [NormedSpace ℝ E] [LocallyCompactSpace E] [μ.IsAddHaarMeasure] [μ.InnerRegular]
    [NormedAddCommGroup V] [NormedSpace ℝ V]

variable {Z : Type*} [MeasurableSpace Z] {L : Measure Z} [IsProbabilityMeasure L]
    {B : Z → ℝ → E}

/-- A family of convolution powers represented by a process with stationary
independent increments, subject to linear operator scaling up to translation. -/
def Centered (L : Measure Z) (B : Z → ℝ → E) (χ : V → (E →+ ℝ)) : Prop :=
  ∀ r > 0, ∃ (R : E ≃L[ℝ] E) (T : V ≃L[ℝ] V) (b : E),
    L.map (fun ω => B ω r) = L.map (fun ω => R (B ω 1)+b) ∧
    (∀ v x, χ (T v) x = χ v (R x))

omit [LocallyCompactSpace E] in
theorem Increments.centered_modulus (h : Increments L B) (hd : Centered L B χ)
    (hc : ∀ v, Continuous (χ v)) :
    ModulusLaw (fun v => fourierTime L B (χ v) 1) := by
  intro r hr
  obtain ⟨R,T,b,hb,he⟩ := hd r hr
  refine ⟨T,fun v => ?_⟩
  have hv := hc v
  have hm : Continuous (wave (χ v)) := by unfold wave; fun_prop
  have hR : Measurable (fun ω => R (B ω 1)+b) :=
    (R.continuous.measurable.comp (h.coordinates 1)).add_const _
  have heq : fourierTime L B (χ v) r =
      fourierTime L B (χ (T v)) 1 * wave (χ v) b := by
    rw [fourierTime,fourierTime,max_eq_left hr.le,max_eq_left zero_le_one,
      ← integral_map (h.coordinates r).aemeasurable hm.aestronglyMeasurable,hb,
      integral_map hR.aemeasurable hm.aestronglyMeasurable,← integral_mul_const]
    apply integral_congr_ae
    filter_upwards with ω
    rw [wave_add]
    simp only [wave,he]
  have ht := congrArg norm heq
  obtain ⟨z,hz⟩ := h.exponential (hc v)
  rw [norm_mul,wave_norm,mul_one] at ht
  change ‖fourierTime L B (χ (T v)) 1‖ = ‖fourierTime L B (χ v) 1‖^r
  rw [← ht,hz _ hr,hz _ one_pos,Complex.ofReal_one,mul_one,
    Complex.norm_exp,Complex.norm_exp,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,
    mul_zero,sub_zero,Real.rpow_def_of_pos (exp_pos _),Real.log_exp]

#print axioms Increments.centered_modulus

end Kinetic

end NonLocalLib.Application.H3Fifth
