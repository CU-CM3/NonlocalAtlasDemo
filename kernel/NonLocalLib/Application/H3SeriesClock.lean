module

public import NonLocalLib.Application.H3GammaSeries
public import NonLocalLib.Application.H3ScaleSolution
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# H3 · Extracting the scale from the inverse clock formula

The transform stated on p. 629 already fixes the time normalization.
Use one positive transform argument, then compare with the actual
inverse-clock resolvent. This does not infer the transform from (2.3).
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.H3.Resolvent
open MeasureTheory Set Filter Topology
open NonLocalLib.Kernel NonLocalLib.Application.H3Fifth Kinetic
open Real InverseClock IndependentLimits Clock Jump

variable {Ω W E : Type*} [MeasurableSpace Ω] [MeasurableSpace W]
    {P : Measure Ω} {Q : Measure W} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    {A : Ω → ℝ → E} {U : W → ℝ → ℝ} {μ : Measure E} {p : ℝ → E → ℝ}
    {g : ℝ → ℝ} {β : ℝ}

def HalfSeries (Q : Measure W) (U : W → ℝ → ℝ) (β : ℝ) : Prop :=
  ∀ t > 0, (∫ w, exp (-(1/2) * inverse (U w) t) ∂Q) =
    ∑' n, Series.term β (-1/2) n t

-- claim: H3-t5-1@1
/-- The inverse-clock series on p. 629 at argument one half forces
unit Laplace scale. Both transformations are computed at parameter one. -/
theorem scale_from_series (c : Law Q U β) (h : Separated Unit Q U)
    (hg : UnitDensity Q U g) (series : HalfSeries Q U β) : clockScale Q U = 1 := by
  have hs := hg.stable c h
  obtain ⟨V,hV,eV⟩ := clock_law hg c
  have ha (t : ℝ) (ht : 0 < t) :
      amplitude g β (1/2) t = ((∑' n, Series.term β (-1/2) n t : ℝ) : ℂ) := by
    rw [← series t ht, ← integral_complex_ofReal]
    let f (y : ℝ) := Complex.exp (-(1/2) * (y:ℂ))
    rw [show amplitude g β (1/2) t = ∫ w, f (inverse (V w) t) ∂Q from
      (hV.test hs ht (f:=f) (by unfold f; fun_prop)).symm]
    apply integral_congr_ae
    filter_upwards [eV] with w hw
    simp only [f,hw,Complex.ofReal_exp,Complex.ofReal_mul,Complex.ofReal_neg,Complex.ofReal_div,
      Complex.ofReal_one,Complex.ofReal_ofNat]
  have hh : laplace 1 (amplitude g β (1/2)) = ((1-(-1/2:ℝ))⁻¹ : ℝ) := by
    rw [← Series.integrated c.order.1.le (show |(-1/2:ℝ)| < 1 by norm_num),
      ← integral_complex_ofReal]
    unfold laplace
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    rw [ha t ht,Complex.ofReal_mul,neg_one_mul]
  rw [hs.amplitude_laplace (by norm_num) (by norm_num),one_rpow,one_rpow,mul_one] at hh
  have v : clockScale Q U / (clockScale Q U + 1/2) = (1-(-1/2:ℝ))⁻¹ := by
    apply Complex.ofReal_injective
    push_cast
    push_cast at hh
    exact hh
  rw [div_eq_iff (by linarith [clock_scale_pos c])] at v
  norm_num at v
  linarith

-- claim: H3-t5-1@1
/-- Conditional reading of journal pp. 629, 633, 636–637. With the
inverse-clock identity at 1/2, the density of the same process solves
(5.4) with coefficient one in the time-Laplace weak formulation.
No claim is made for an arbitrary normalization in (2.3). -/
theorem solution_from_series [SFinite μ] [μ.IsAddRightInvariant] [NullSingletonClass μ]
    (m : Increments P A) (d : Densities μ p) (hd : Marginals P A μ p)
    (c : Law Q U β) (h : Free Q U) (hg : UnitDensity Q U g)
    (series : HalfSeries Q U β) :
    Marginals (P.prod Q) (Jump.motion A U) μ (density g β p) ∧
    Equation μ p (density g β p) β 1 := by
  have a := at_scale m d hd c h hg
  exact ⟨a.1, a.2.2.1.mpr (scale_from_series c (h Unit) hg series)⟩

#print axioms scale_from_series
#print axioms solution_from_series
end NonLocalLib.Application.H3.Resolvent
