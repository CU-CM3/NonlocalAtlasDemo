module

public import NonLocalLib.Application.H7FifthFraction
import Mathlib.Analysis.Complex.Convex
import Mathlib.Analysis.Convex.PathConnected
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# H7 · The Stieltjes transform on the whole slit plane
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.H7.Fifth
open Real Filter Topology Set MeasureTheory
open scoped NNReal ENNReal
variable {α τ t s r p : ℝ} {x y z : ℂ} {μ : Measure ℝ}

theorem fraction_holomorphic (ha : 0 < α) (ha' : α < 1) :
    DifferentiableOn ℂ (fun x => ∫ s, fraction α x s ∂positiveLine) Complex.slitPlane := by
  intro x hx
  obtain ⟨c,hc,D,hD,h⟩ := local_separation hx
  have hh := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := fraction α) (F' := derivativeTerm α) hD
    (Eventually.of_forall fun z => (fraction_meas α z).aestronglyMeasurable)
    (fraction_integrable ha ha' hx) (derivative_meas α x).aestronglyMeasurable ?_
    ((stieltjes_integrable_real ha ha' zero_lt_one).const_mul (c^2)) ?_
  · exact hh.2.differentiableAt.differentiableWithinAt
  · exact positive_ae.mono fun s hs y hy => derivative_bound hc hs (h y hy s hs.le) α
  · exact positive_ae.mono fun s hs y hy =>
      fraction_deriv (norm_pos_iff.mp (denom_pos hc hs (h y hy s hs.le))) α

theorem fraction_real (ha : 0 < α) (ha' : α < 1) (hr : 0 < r) :
    (∫ s, fraction α (r:ℂ) s ∂positiveLine) = (r:ℂ)^((α-1:ℝ):ℂ) * betaNorm α := by
  have he : fraction α (r:ℂ) = fun s : ℝ => ((s^(α-1)/(r+s) : ℝ):ℂ) := by
    ext s
    simp only [fraction,Complex.ofReal_div,Complex.ofReal_add]
  rw [he,integral_complex_ofReal,stieltjes_real ha ha' hr,Complex.ofReal_mul,
    Complex.ofReal_cpow hr.le]

theorem stieltjes_complex (ha : 0 < α) (ha' : α < 1) (hx : x ∈ Complex.slitPlane) :
    (∫ s, fraction α x s ∂positiveLine) = x^((α-1:ℝ):ℂ) * betaNorm α := by
  have hg : DifferentiableOn ℂ (fun w : ℂ => w^((α-1:ℝ):ℂ) * betaNorm α)
      Complex.slitPlane :=
    (differentiableOn_id.cpow_const (fun _ h => h)).mul_const _
  have ht : Tendsto (fun r : ℝ => (r:ℂ)) (𝓝[>] (1:ℝ)) (𝓝[≠] (1:ℂ)) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨?_,?_⟩
    · simpa using (Complex.continuous_ofReal.tendsto 1).mono_left
        (nhdsWithin_le_nhds (s := Ioi (1:ℝ)))
    filter_upwards [self_mem_nhdsWithin] with r hr
    simpa using (ne_of_gt (show 1 < r from hr))
  refine (fraction_holomorphic ha ha').analyticOnNhd Complex.isOpen_slitPlane
    |>.eqOn_of_preconnected_of_frequently_eq (hg.analyticOnNhd Complex.isOpen_slitPlane)
      (Complex.starConvex_one_slitPlane.isPathConnected (by simp)).isConnected.isPreconnected (z₀ := (1:ℂ)) (by simp)
      (ht.frequently ?_) hx
  exact ((eventually_mem_set.mpr (self_mem_nhdsWithin (s := Ioi (1:ℝ)))).frequently.mono
    fun _ hr => fraction_real ha ha' (zero_lt_one.trans hr))

#print axioms stieltjes_complex

end NonLocalLib.Application.H7.Fifth
