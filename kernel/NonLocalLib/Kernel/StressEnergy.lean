module
public import NonLocalLib.Kernel.BondRates
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Physical energy as an integral against the weighted bond measure
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Kernel.BondPassage
open MeasureTheory Filter Topology Set Metric
open scoped ENNReal NNReal RealInnerProductSpace
open NonLocalLib.Kernel.SliceLimit
variable {f p J : ℝ → ℝ} {a b s t r C B K M ε η : ℝ} {m : ℕ}
variable {d : ℕ} {U D : Set (Body d)} {q x ξ : Body d} {δ : ℕ → ℝ}
variable {V : Type*} [NormedAddCommGroup V] [MeasurableSpace V]
  {w u : Body d → V} {z : ℕ → Body d → V}
variable {μ : Measure (Body d)} (P : Projection (Body d) V)

theorem cost_nonneg (H : Potential f a b) (he : 0 < ε) (w : Body d → V) (z : Pair d) :
    0 ≤ costAt P f ε w z := by
  have hs := mul_pos he (radius_pos z.1)
  exact div_nonneg (H.nonneg (mul_nonneg hs.le (sq_nonneg _))) hs.le

theorem cost_read (H : Potential f a b) (he : 0 < ε) (w : Body d → V) (z : Pair d) :
    ENNReal.ofReal (costAt P f ε w z) =
      P.bond (direction 0) (fun i => ε*radius i) f w z := by
  obtain ⟨ξ,x⟩ := z
  by_cases hx : ξ = 0
  · simp [hx,costAt,chord,loadCost,Projection.bond,direction,radius,H.origin]
  have hs := mul_pos he (radius_pos ξ)
  simp only [costAt,loadCost,chord,Projection.bond,radial_step hx]
  rw [div_pow,← mul_div_assoc,sq (ε * radius ξ),mul_div_mul_left _ _ hs.ne']

theorem cost_integral (H : Potential f a b) (he : 0 < ε)
    (C : ℝ) (hj : Measurable J) (hw : Measurable w) (U : Set (Body d)) :
    (∫⁻ z, ENNReal.ofReal (costAt P f ε w z) ∂(bondMeasure d C J).prod (volume.restrict U)) =
      P.potential U C J f ε w := by
  rw [lintegral_prod _ (cost_meas P H hw ε).ennreal_ofReal.aemeasurable,
    ← P.energy_eq H he C hj 0 hw]
  exact lintegral_congr fun ξ => lintegral_congr fun x => cost_read P H he w (ξ,x)

theorem cost_bound (H : Potential f a b) (he : 0 < ε)
    (hj : Measurable J) (hw : Measurable w)
    (hu : P.potential U C J f ε w ≤ ENNReal.ofReal M) (hM : 0 ≤ M) :
    Integrable (costAt P f ε w) ((bondMeasure d C J).prod (volume.restrict U)) ∧
    (∫ z, costAt P f ε w z ∂(bondMeasure d C J).prod (volume.restrict U)) ≤ M := by
  have heq := cost_integral P H he C hj hw U
  have hn := Eventually.of_forall (cost_nonneg P H he w)
    (f := ae ((bondMeasure d C J).prod (volume.restrict U)))
  have hm := (cost_meas P H hw ε).aestronglyMeasurable
    (μ := (bondMeasure d C J).prod (volume.restrict U))
  refine ⟨?_,?_⟩
  · exact ⟨hm,(hasFiniteIntegral_iff_ofReal hn).mpr
      ((heq.trans_le hu).trans_lt ENNReal.ofReal_lt_top)⟩
  rw [integral_eq_lintegral_of_nonneg_ae hn hm,heq]
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hu).trans_eq (ENNReal.toReal_ofReal hM)

#print axioms cost_nonneg
#print axioms cost_read
#print axioms cost_integral
#print axioms cost_bound

end NonLocalLib.Kernel.BondPassage
