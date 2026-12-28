module

public import NonLocalLib.Application.H3Resize
public import NonLocalLib.Application.H3SameMotion
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# H3 · The role of the unit stable normalization in (5.4)

The unit exponent on p. 637 is tracked separately from the free
normalization in (2.3). Carry each admissible positive rescaling from
the same input waits through the path theorem and its actual density.
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.H3.Resolvent

open MeasureTheory Set Filter Topology
open scoped RealInnerProductSpace ENNReal
open NonLocalLib.Kernel NonLocalLib.Application.H3Fifth Kinetic
open Real Function ProbabilityTheory ShiftResolvent
open Clock IndependentLimits Jump Skorokhod

variable {Ω W E : Type*} [MeasurableSpace Ω] [MeasurableSpace W]
    {P : Measure Ω} {Q : Measure W} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    {A : Ω → ℝ → E} {U : W → ℝ → ℝ} {μ : Measure E} {p : ℝ → E → ℝ}
    {φ : E → ℂ} {g : ℝ → ℝ} {β κ s t r a : ℝ}

variable [SFinite μ] [μ.IsAddRightInvariant] [NullSingletonClass μ]

-- claim: H3-t5-1@1
/-- Equations (4.7) and (5.4) in the time-Laplace distributional
form on the bounded continuous unit ball. The generator acts by the
right derivative of the actual convolution after transformation. The
coefficient one corresponds exactly to a unit Laplace scale. This
does not silently add that normalization to (2.3). -/
theorem at_scale (m : Increments P A) (d : Densities μ p)
    (hd : Marginals P A μ p) (c : Law Q U β) (h : Free Q U)
    (hg : UnitDensity Q U g) :
    Marginals (P.prod Q) (Jump.motion A U) μ (density g β p) ∧
    (∀ b, Equation μ p (density g β p) β b ↔ b = (clockScale Q U)⁻¹) ∧
    (Equation μ p (density g β p) β 1 ↔ clockScale Q U = 1) ∧
    (∀ a > 0, Equation μ p (density (resized a g) β p) β 1 ↔
      a = ((clockScale Q U)⁻¹)^(β⁻¹)) := by
  obtain ⟨hm,hh,he⟩ := stochastic m d hd c (h Unit) hg
  refine ⟨hm,hh,he,?_⟩
  intro a ha
  have hp := clock_scale_pos c
  have hv := (stochastic m d hd (clock_adjust c ha) (free_adjust h a Unit)
    (adjusted_density c (h Unit) hg ha)).2.2
  rw [hv,scale_adjust c (h Unit) ha]
  constructor
  · intro hu
    have hx : a^β = (clockScale Q U)⁻¹ := eq_inv_of_mul_eq_one_right hu
    rw [← hx,Real.rpow_rpow_inv ha.le c.order.1.ne']
  intro hu
  rw [hu,Real.rpow_inv_rpow (inv_nonneg.mpr hp.le) c.order.1.ne',mul_inv_cancel₀ hp.ne']

variable {G H : Type*} [MeasurableSpace G] [MeasurableSpace H]
    {R : Measure G} {L : Measure H} [IsProbabilityMeasure R] [IsProbabilityMeasure L]
    [NormedSpace ℝ E] [SecondCountableTopology (E →L[ℝ] E)] {Y : ℕ → G → E}
    {B : ℝ → E ≃L[ℝ] E} {K : ℝ → E →L[ℝ] E}
    {J : ℕ → H → ℝ} {b : ℕ → ℝ} {q : ℝ → ℝ}

-- claim: H3-t5-1@1
/-- Under a positive rescaling of the normalizing constants in
(2.3) the same waits and jumps still give a path limit. Its density
has generator coefficient 1/(κ a^β) for the original spatial L. -/
theorem adjusted_solution (v : Attraction R P Y B K A) (hi : Free P A)
    (w : Attracted L Q J b U) (c : Law Q U β) (h : Free Q U)
    (hk : Tendsto (fun r => normal b (q r)*r) atTop (𝓝 1))
    (d : Densities μ p) (hd : Marginals P A μ p) (hg : UnitDensity Q U g) (ha : 0 < a) :
    Weak ClosedM (R.prod L) (trials B Y (fun r => q (a*r)) J) atTop
      (P.prod Q) (Jump.motion A (adjust a U)) ∧
    Marginals (P.prod Q) (Jump.motion A (adjust a U)) μ (density (resized a g) β p) ∧
    (∀ b, Equation μ p (density (resized a g) β p) β b ↔ b = (clockScale Q U*a^β)⁻¹) := by
  obtain ⟨w',hk'⟩ := adjust_attraction w ha hk
  have hf := free_adjust h a
  have hc := clock_adjust c ha
  have hv := renewal_m1 v hi w' hc hf (q := fun r => q (a*r)) hk'
  have he := stochastic (same_motion v hi) d hd hc (hf Unit) (adjusted_density c (h Unit) hg ha)
  rw [scale_adjust c (h Unit) ha] at he
  exact ⟨hv.2.2.2.2.2.1,he.1,he.2.1⟩

#print axioms at_scale
#print axioms adjusted_solution

end NonLocalLib.Application.H3.Resolvent
