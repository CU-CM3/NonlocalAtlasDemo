module

public import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-!
# E7 · Regularized entropy on a finite time interval

Caffarelli and Vázquez, arXiv:1001.0410v2, PDF pp. 11–12.
-/

public section
namespace NonLocalLib.Application.E7Entropy
open MeasureTheory Real Filter Topology

/-- Equivalent form of the regularized entropy density, equal to
zero at zero. This expression is continuous even at (μ,u) = (0,0). -/
noncomputable def entropy (μ u : ℝ) : ℝ := (u+μ)*log (u+μ) - μ * log μ

-- claim: E7-t3-2@1
/-- Identify the first two derivatives of the density in the first
energy inequality and control its correction by the mass density.
The weak solution construction and space-time integration by parts
are separate steps. -/
theorem mobilities {μ x : ℝ} (hm : 0 < μ) (hx : 0 ≤ x) :
    entropy μ x = x * log (x+μ) + μ * log (1+x/μ) ∧
    HasDerivAt (entropy μ) (1+log (x+μ)) x ∧
    HasDerivAt (fun y => 1+log (y+μ)) (1/(x+μ)) x ∧
    0 ≤ μ * log (1+x/μ) ∧ μ * log (1+x/μ) ≤ x := by
  have hs : 0 < x+μ := by positivity
  have hd := (hasDerivAt_id' x).add_const μ
  have hl : HasDerivAt (fun y => log (y+μ)) (1/(x+μ)) x := hd.log hs.ne'
  have hp := (hd.mul hl).sub_const (μ*log μ)
  refine ⟨?_, ?_, hl.const_add 1, ?_, ?_⟩
  · unfold entropy
    rw [show 1+x/μ = (x+μ)/μ by field_simp; ring, log_div hs.ne' hm.ne']
    ring
  · have e : 1*log (x+μ) + (x+μ)*(1/(x+μ)) = 1+log (x+μ) := by field_simp; ring
    rw [e] at hp
    exact hp
  · exact mul_nonneg hm.le (log_nonneg (le_add_of_nonneg_right (by positivity)))
  · have h := log_le_sub_one_of_pos (show 0 < 1+x/μ by positivity)
    have e : μ*(x/μ) = x := by field_simp
    linarith [mul_le_mul_of_nonneg_left h hm.le]

#print axioms mobilities

variable {X : Type*} [MeasurableSpace X] {ν : Measure X}

/-- Convergence of the integral under a common integrable majorant.
Continuity of x log x removes the need for positivity away from zero. -/
theorem entropy_limit {μ : ℕ → ℝ} {U : ℕ → X → ℝ} {u g : X → ℝ}
    (hm : Tendsto μ atTop (𝓝 0))
    (hu : ∀ᵐ x ∂ν, Tendsto (fun i => U i x) atTop (𝓝 (u x)))
    (hU : ∀ i, AEStronglyMeasurable (fun x => entropy (μ i) (U i x)) ν)
    (hg : Integrable g ν)
    (hb : ∀ i, ∀ᵐ x ∂ν, ‖entropy (μ i) (U i x)‖ ≤ g x) :
    Tendsto (fun i => ∫ x, entropy (μ i) (U i x) ∂ν) atTop
      (𝓝 (∫ x, u x * log (u x) ∂ν)) := by
  refine tendsto_integral_of_dominated_convergence g hU hg hb ?_
  filter_upwards [hu] with x hx
  have h := (continuous_mul_log.continuousAt.tendsto.comp (hx.add hm)).sub
    (continuous_mul_log.continuousAt.tendsto.comp hm)
  simpa only [add_zero, zero_mul, sub_zero, Function.comp_def, entropy] using h

-- claim: E7-t4-1@1
/-- Pass the entropy terms of (4.3) to the zero-regularization
limit on a fixed finite interval. Assume the two a.e. limits,
integrable entropy majorants at the endpoints, approximate energy
inequalities and a lower bound for the limiting cost via liminf.
No global-in-time square integrability conclusion is drawn. -/
theorem finite_entropy {μ D : ℕ → ℝ} {d : ℝ}
    {U V : ℕ → X → ℝ} {u v g k : X → ℝ}
    (hm : Tendsto μ atTop (𝓝 0))
    (hu : ∀ᵐ x ∂ν, Tendsto (fun i => U i x) atTop (𝓝 (u x)))
    (hv : ∀ᵐ x ∂ν, Tendsto (fun i => V i x) atTop (𝓝 (v x)))
    (hU : ∀ i, AEStronglyMeasurable (fun x => entropy (μ i) (U i x)) ν)
    (hV : ∀ i, AEStronglyMeasurable (fun x => entropy (μ i) (V i x)) ν)
    (hg : Integrable g ν) (hk : Integrable k ν)
    (hb : ∀ i, ∀ᵐ x ∂ν, ‖entropy (μ i) (U i x)‖ ≤ g x)
    (hc : ∀ i, ∀ᵐ x ∂ν, ‖entropy (μ i) (V i x)‖ ≤ k x)
    (hd : ∀ i, 0 ≤ D i)
    (hl : d ≤ liminf D atTop)
    (he : ∀ i, D i + (∫ x, entropy (μ i) (U i x) ∂ν) ≤
        ∫ x, entropy (μ i) (V i x) ∂ν) :
    d + (∫ x, u x * log (u x) ∂ν) ≤ ∫ x, v x * log (v x) ∂ν := by
  have ht := (entropy_limit hm hv hV hk hc).sub (entropy_limit hm hu hU hg hb)
  rw [← le_sub_iff_add_le]
  have lb : IsBoundedUnder (· ≥ ·) atTop D := ⟨0, eventually_map.mpr (Eventually.of_forall hd)⟩
  have up : D ≤ᶠ[atTop] _ := Eventually.of_forall fun i => le_sub_iff_add_le.mpr (he i)
  refine hl.trans (le_trans ?_ ht.liminf_eq.le)
  exact liminf_le_liminf up lb ht.isBoundedUnder_le.isCoboundedUnder_ge

#print axioms finite_entropy

end NonLocalLib.Application.E7Entropy
