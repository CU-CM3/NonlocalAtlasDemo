module

public import NonLocalLib.Application.N4MeshRigidity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Comparison of a local first difference with the fractional quadratic density
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.N4.Conforming
open MeasureTheory Filter Topology Set Metric
open Real
open scoped ENNReal NNReal Classical BigOperators

open E6MildTests E6Conservation E12Energy E5Tests Module
open F1.Endpoint F1.Endpoint.Region

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]
    {μ : Measure E} [μ.IsAddHaarMeasure] {s p t a L A B h C R ε : ℝ}
    {u v f g : E → ℝ} {Ω K : Set E} {x y z : E}


omit [μ.IsAddHaarMeasure] in
theorem from_square (h : Integrable (fun q => inc u q ^ 2) (pairs μ s)) :
    Integrable (fun q : E × E => radial (exponent E (2*s)) (q.1-q.2) * inc u q ^ 2)
      (μ.prod μ) := by
  let D := fun q : E × E =>
    ENNReal.ofReal (1 * radial (exponent E (2*s)) (q.1-q.2))
  have hd : Measurable D := by unfold D radial;fun_prop
  have hf : ∀ᵐ q ∂μ.prod μ, D q < ⊤ := Eventually.of_forall fun _ => ENNReal.ofReal_lt_top
  have he : Integrable (fun q => (D q).toReal • inc u q ^ 2) (μ.prod μ) :=
    (integrable_withDensity_iff_integrable_smul' hd hf).mp h
  simpa only [D,one_mul,ENNReal.toReal_ofReal (rad_nn _ _),smul_eq_mul] using he

theorem gap_control (hK : MeasurableSet K) (hc : Convex ℝ K) (hs : 1/2 ≤ s)
    (hv : Measurable v) (h : Integrable (fun q => inc u q ^ 2) (pairs μ s))
    (hle : ∀ᵐ q ∂μ.prod μ, q.1 ∈ K → q.2 ∈ K →
      |v q.1-v q.2| ≤ C * inc u q ^ 2) :
    ∀ᵐ q ∂μ.prod μ, q.1 ∈ K → q.2 ∈ K → v q.1 = v q.2 := by
  apply rigidity hc hs
  intro t ht
  have hm : Measurable (tilt K v (exponent E (2*s)) t) := by
    apply Measurable.indicator _ (hK.prod hK)
    unfold radial
    fun_prop
  apply ((from_square h).const_mul |C|).mono' hm.aestronglyMeasurable
  filter_upwards [hle] with q hq
  rw [Real.norm_of_nonneg (tilt_nn _ _ _ ht q)]
  by_cases hmem : q ∈ K ×ˢ K
  · rw [tilt,indicator_of_mem hmem]
    have hh := (hq hmem.1 hmem.2).trans
      (mul_le_mul_of_nonneg_right (le_abs_self C) (sq_nonneg _))
    rw [mul_left_comm |C|]
    exact (div_le_self (mul_nonneg (rad_nn _ _) (abs_nonneg _))
      (le_add_of_nonneg_right (by positivity))).trans
      (mul_le_mul_of_nonneg_left hh (rad_nn _ _))
  rw [tilt,indicator_of_notMem hmem]
  exact mul_nonneg (abs_nonneg _) (mul_nonneg (rad_nn _ _) (sq_nonneg _))

end NonLocalLib.Application.N4.Conforming
