module
public import NonLocalLib.Kernel.SliceRetainedLower
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The clipped contribution and the cost of the zero extension
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Kernel.SliceLimit
open scoped RealInnerProductSpace
open MeasureTheory Filter Topology Set Metric
open scoped ENNReal

variable {d : ℕ} {q : Body d} {U O : Set (Body d)}
variable {V : Type*} [NormedAddCommGroup V] [MeasurableSpace V]
variable {w : Body d → V} {z : ℕ → Body d → V}
variable {f J : ℝ → ℝ} {a b M C K ε : ℝ} {δ : ℕ → ℝ}
variable (P : Projection (Body d) V)

theorem Projection.paired_le_all (hj : Measurable J) (hf : Measurable f)
    (hw : Measurable w) (U : Set (Body d)) (ε C : ℝ) :
    P.paired U C J f ε w ≤ P.potential univ C J f ε w := by
  rw [P.position_first hj hf hw,Measure.restrict_univ,paired]
  apply lintegral_mono
  intro ξ
  refine (setLIntegral_le_lintegral U _).trans ?_
  apply lintegral_mono
  intro x
  dsimp only
  by_cases h : x+ε • ξ ∈ U
  · rw [indicator_of_mem h]
  rw [indicator_of_notMem h]
  exact bot_le

theorem Projection.contained (h₀ : f 0 = 0) (hU : IsOpen U) {ρ : ℝ}
    (hc : Clearance U w ρ) (he : 0 < ε) (hr : ε < ρ) (C : ℝ) (J : ℝ → ℝ) :
    P.potential univ C J f ε w = P.potential U C J f ε w := by
  rw [potential,Measure.restrict_univ,potential,← lintegral_indicator hU.measurableSet]
  apply lintegral_congr
  intro x
  by_cases hx : x ∈ U
  · rw [indicator_of_mem hx]
  rw [indicator_of_notMem hx]
  have hz : w x = 0 := by_contra fun hn => hx (hc x hn (mem_ball_self (he.trans hr)))
  rw [← lintegral_zero (μ := volume.restrict (ball (0:Body d) 1))]
  apply lintegral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_ball] with ξ hξ
  rw [mem_ball,dist_zero_right] at hξ
  have hy : w (x+ε • ξ) = 0 := by
    by_contra hn
    apply hx
    apply hc _ hn
    rw [mem_ball,dist_self_add_right,norm_smul,Real.norm_of_nonneg he.le]
    exact (mul_le_of_le_one_right he.le hξ.le).trans_lt hr
  simp [hz,hy,h₀]

theorem Projection.paired_extend (he : 0 < ε) (C : ℝ) (J f : ℝ → ℝ) (w : Body d → V) :
    P.paired U C J (extend f) ε w = P.paired U C J f ε w := by
  unfold paired
  apply lintegral_congr
  intro ξ
  apply lintegral_congr
  intro x
  simp only [density,extend,max_eq_right (show 0 ≤
    (P.read (ξ,w (x+ε • ξ)) - P.read (ξ,w x)) ^ 2 / (ε * ‖ξ‖) by positivity)]

theorem Projection.physical_count (hs : P.reversible)
    (hf : Measurable (extend f)) (h₀ : extend f 0 = 0)
    (hj : Measurable J) (hw : Measurable w) (hU : MeasurableSet U)
    (hz : ∀ x ∉ U, w x = 0) (he : 0 < ε) (C : ℝ) :
    P.potential univ C J f ε w + P.paired U C J f ε w = 2 * P.potential U C J f ε w := by
  have h := P.bond_count hs hj hf h₀ hw hU hz ε C
  rwa [P.potential_extend he,P.paired_extend he,P.potential_extend he] at h

#print axioms Projection.paired_le_all
#print axioms Projection.contained
#print axioms Projection.paired_extend
#print axioms Projection.physical_count

end NonLocalLib.Kernel.SliceLimit
