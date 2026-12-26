module

public import NonLocalLib.Application.G8ContinueMeans
public import NonLocalLib.Application.G8Trace
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Local trace estimates, with room for labels close to the boundary
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.G8.Balls
open MeasureTheory Set Metric Filter Topology Module
open scoped ENNReal

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  {μ : Measure E} [μ.IsAddHaarMeasure] {z : E} {r : ℝ}
open Real NonLocalLib.Kernel.Campanato
variable [Nontrivial E] {Ω : Set E} {u v γ : E → ℝ} {G H : E → E →L[ℝ] ℝ}
  {s a L R : ℝ}


def normH (μ : Measure E) (Ω : Set E) (γ : E → ℝ) (u : E → ℝ) (G : E → E →L[ℝ] ℝ) :=
  √(size μ Ω u ^ 2 + energy μ Ω γ G)

def boundC (μ : Measure E) (a L R : ℝ) :=
  (√(unit μ))⁻¹ * R ^ (- ((finrank ℝ E : ℝ) / 2)) + traceC μ a L * R ^ order E a

omit [BorelSpace E] [Nontrivial E] in
theorem boundC_pos (μ : Measure E) [μ.IsAddHaarMeasure]
    (ha : (finrank ℝ E : ℝ) < a+2) (hL : 0 < L) (hR : 0 < R) :
    0 < boundC μ a L R :=
  add_pos (mul_pos (inv_pos.mpr (sqrt_pos.2 (unit_pos μ))) (rpow_pos_of_pos hR _))
    (mul_pos (traceC_pos μ ha hL) (rpow_pos_of_pos hR _))

theorem point_bound (Z : Label μ Ω γ z a L R) (U : Weighted μ Ω γ u G)
    (ha : (finrank ℝ E : ℝ) < a+2) :
    |trace μ u z| ≤ boundC μ a L R * normH μ Ω γ u G := by
  have b₁ := average_bound U.value Z.interior Z.positive
  have b₂ := (to_trace Z U ha Z.positive le_rfl).2
  have he := U.energy_nonneg
  have ht := traceC_pos μ ha Z.majorant
  have hr := Z.positive
  have hx : size μ Ω u ≤ normH μ Ω γ u G := by
    unfold normH
    exact (le_abs_self _).trans ((sqrt_sq_eq_abs _).symm.le.trans
      (sqrt_le_sqrt (le_add_of_nonneg_right he)))
  have hy : √(energy μ Ω γ G) ≤ normH μ Ω γ u G :=
    sqrt_le_sqrt (le_add_of_nonneg_left (sq_nonneg _))
  rw [← Real.norm_eq_abs,← dist_zero_right]
  refine (dist_triangle _ (mean μ z R u) _).trans ?_
  rw [dist_zero_right,Real.norm_eq_abs,dist_comm,add_comm]
  apply (add_le_add b₁ b₂).trans
  rw [boundC,add_mul, ←mul_assoc, mul_right_comm (traceC μ a L)]
  exact add_le_add (mul_le_mul_of_nonneg_left hx (by positivity))
    (mul_le_mul_of_nonneg_left hy (by positivity))

theorem across (Z : Label μ Ω γ z a L R) (U : Weighted μ Ω γ u G)
    (V : Weighted μ Ω γ v H) (ha : (finrank ℝ E : ℝ) < a+2)
    (hr : 0 < r) (hR : r ≤ R) :
    dist (trace μ u z) (trace μ v z) ≤ (√(unit μ))⁻¹ *
        (r ^ (- ((finrank ℝ E : ℝ)/2)) * size μ Ω (u-v)) +
      traceC μ a L * (r ^ order E a * (√(energy μ Ω γ G) + √(energy μ Ω γ H))) := by
  have hu := (to_trace Z U ha hr hR).2
  have hv := (to_trace Z V ha hr hR).2
  have hb := mean_difference U.value V.value (Z.subset hR) hr
  rw [dist_comm] at hu
  apply (dist_triangle _ (mean μ z r u) _).trans
  apply (add_le_add hu ((dist_triangle _ (mean μ z r v) _).trans (add_le_add hb hv))).trans_eq
  ring

theorem interpolation (Z : Label μ Ω γ z a L R) (U : Weighted μ Ω γ u G)
    (V : Weighted μ Ω γ v H) (ha : (finrank ℝ E : ℝ) < a+2)
    (hs : 0 < s) (h : size μ Ω (u-v) ^ (2/(a+2)) ≤ s/2) :
    dist (trace μ u z) (trace μ v z) ≤ boundC μ a L (R / s) *
      (1 + (√(energy μ Ω γ G) + √(energy μ Ω γ H))) *
        size μ Ω (u-v) ^ (1 - (finrank ℝ E : ℝ)/(a+2)) := by
  have hd : (0:ℝ) < finrank ℝ E := by exact_mod_cast Module.finrank_pos
  have he : 0 ≤ size μ Ω (u-v) := sqrt_nonneg _
  apply G8Trace.trace_interpolation he hd ha hs h
  intro q hq hq'
  have hR := Z.positive
  have hk : 0 < R / s := by positivity
  have hk' : R / s * q ≤ R := by
    rw [div_mul_eq_mul_div,div_le_iff₀ hs]
    exact mul_le_mul_of_nonneg_left (by linarith) hR.le
  apply (across Z U V ha (mul_pos hk hq) hk').trans
  rw [mul_rpow hk.le hq.le, mul_rpow hk.le hq.le,boundC]
  let x := q^(- ((finrank ℝ E : ℝ)/2))*size μ Ω (u-v)
  let y := q^order E a * (√(energy μ Ω γ G) + √(energy μ Ω γ H))
  let A := (√(unit μ))⁻¹ * (R/s)^(- ((finrank ℝ E : ℝ)/2))
  let B := traceC μ a L * (R/s)^order E a
  have h₁ : 0 ≤ A * y := by unfold A y; positivity
  have ht := traceC_pos μ ha Z.majorant
  have h₂ : 0 ≤ B * x := by unfold B x; positivity
  unfold B x at h₂
  unfold A y at h₁
  unfold order at *
  linarith

end NonLocalLib.Application.G8.Balls
