module

public import NonLocalLib.Application.E5ParabolicDistances
public import NonLocalLib.Application.E5ParabolicTest
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Propagation of the adverse part of the exterior pressure
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.E5Parabolic
open MeasureTheory Filter Topology Set Metric
open Module Real
open scoped ENNReal NNReal RealInnerProductSpace Classical ContDiff

open E6MildTests E6Conservation E12Energy E5Tests
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] [Nontrivial E]
    {μ : Measure E} [μ.IsAddHaarMeasure] {x y z : E}
    {a b e j s t h k d c p m w l A B C D L M K H α β δ κ θ ε q r R : ℝ}
    {u v f g φ ψ : E → ℝ}
local notation "dim" => finrank ℝ E
local notation "α₁" => exponent E 1

def Limited {X : Type*} [MeasurableSpace X] (μ : Measure X) (u : X → ℝ) : Prop :=
  Measurable u ∧ ∃ B, E6StepMoment.Cap μ u B

def debit (z : E) (R : ℝ) (u : E → ℝ) (x : E) := exterior z R x * max (-u x) 0
def burden (μ : Measure E) (z : E) (R : ℝ) (u : E → ℝ) := ∫ x, debit z R u x ∂μ

omit [NormedAddCommGroup E] [NormedSpace ℝ E] [BorelSpace E] [FiniteDimensional ℝ E] [Nontrivial E] [μ.IsAddHaarMeasure] in
theorem Limited.gap (hu : Limited μ u) (e j : ℝ) : Limited μ (gap e j u) := by
  obtain ⟨hm,B,hb⟩ := hu
  refine ⟨measurable_const.mul (hm.sub measurable_const),|j| * (B + |e|),?_⟩
  filter_upwards [hb] with y hy
  rw [E5Parabolic.gap,abs_mul]
  exact mul_le_mul_of_nonneg_left ((abs_sub _ _).trans (add_le_add_left hy _)) (abs_nonneg _)

omit [BorelSpace E] [Nontrivial E] in
theorem Limited.on_ball (hu : Limited μ u) (z : E) (R : ℝ) : IntegrableOn u (ball z R) μ := by
  let : IsFiniteMeasure (μ.restrict (ball z R)) := isFiniteMeasure_restrict.mpr measure_ball_lt_top.ne
  obtain ⟨hm,B,hb⟩ := hu
  apply (integrable_const B).mono' hm.aestronglyMeasurable
  filter_upwards [ae_restrict_of_ae hb] with y hy
  rwa [Real.norm_eq_abs]

theorem debit_int (hr : 0 < R) (hu : Limited μ u) : Integrable (debit z R u) μ := by
  obtain ⟨hm,B,hb⟩ := hu
  apply (exterior_integrable μ hr z).mul_bdd
    ((hm.neg.max measurable_const).aestronglyMeasurable) (c:=B)
  filter_upwards [hb] with x hx
  rw [Real.norm_eq_abs,abs_of_nonneg (le_max_right _ _)]
  exact max_le ((neg_le_abs _).trans hx) ((abs_nonneg _).trans hx)

omit [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] [Nontrivial E] in
theorem debit_nonneg (z : E) (R : ℝ) (u : E → ℝ) (x : E) : 0 ≤ debit z R u x :=
  mul_nonneg (exterior_nn _ _ _) (le_max_right _ _)

theorem shift_burden (hR : 0 < R) (hr : 0 < r) (hu : Limited μ u) (hv : Limited μ v)
    (h₀ : ∀ᵐ x ∂μ, x ∈ ball z R → 0 ≤ u x)
    (hd : 0 ≤ d) (he : ∀ᵐ x ∂μ, u x - d ≤ v x) :
    burden μ z r v ≤ burden μ z R u + d * (tailC μ / r) := by
  unfold burden
  rw [← exterior_mass μ hr z,← integral_const_mul,
    ← integral_add (debit_int hR hu) ((exterior_integrable μ hr z).const_mul _)]
  apply integral_mono_ae (debit_int hr hv)
    ((debit_int hR hu).add ((exterior_integrable μ hr z).const_mul _))
  filter_upwards [h₀,he] with x hx hx'
  change debit z r v x ≤ debit z R u x + d * exterior z r x
  have ht := exterior_nn z r x
  by_cases hi : x ∈ ball z R
  · apply le_add_of_nonneg_of_le (debit_nonneg _ _ _ _)
    rw [debit,mul_comm d]
    exact mul_le_mul_of_nonneg_left (max_le (by linarith [hx hi]) hd) ht
  by_cases hj : x ∈ ball z r
  · rw [debit,exterior,ite_eq_left hj,zero_mul]
    exact add_nonneg (debit_nonneg _ _ _ _) (mul_nonneg hd le_rfl)
  have he' : exterior z R x = exterior z r x := by
    rw [exterior,exterior,ite_eq_right hi,ite_eq_right hj]
  rw [debit,debit,he',mul_comm d,← mul_add]
  apply mul_le_mul_of_nonneg_left _ ht
  exact max_le (by linarith [le_max_left (-u x) 0]) (add_nonneg (le_max_right _ _) hd)

end NonLocalLib.Application.E5Parabolic
