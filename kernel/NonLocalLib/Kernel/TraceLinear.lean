module
public import NonLocalLib.Kernel.CapError
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Linearity of mean traces and bounded linear changes of range
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Kernel.Slicing
open MeasureTheory Filter Topology Set Metric
open scoped ENNReal NNReal RealInnerProductSpace
open Module
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {D A J : Set E} {e n x : E} {r : ℝ}
variable {L K σ δ : ℝ} {P : Set E}
variable {F : Type*} [NormedAddCommGroup F] {u : E → F} {c : F}

variable {v : E → F} {b : F} {G : Type*} [NormedAddCommGroup G]
variable {g : F → G}

theorem capTrace.add (h : capTrace u x n c) (h' : capTrace v x n b)
    (hu : Integrable u volume) (hv : Integrable v volume) :
    capTrace (fun y => u y + v y) x n (c+b) := by
  have ht := Tendsto.add h h'
  rw [add_zero] at ht
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht
    (fun r => div_nonneg (integral_nonneg fun y => norm_nonneg _) measureReal_nonneg) ?_
  intro r
  simp only [← add_div]
  apply div_le_div_of_nonneg_right _ measureReal_nonneg
  have hi := cap_integrable hu x n c r
  have hj := cap_integrable hv x n b r
  rw [← integral_add hi hj]
  apply integral_mono (cap_integrable (hu.add hv) x n (c+b) r) (hi.add hj)
  intro y
  change ‖u y + v y - (c+b)‖ ≤ ‖u y-c‖ + ‖v y-b‖
  rw [add_sub_add_comm]; exact norm_add_le _ _

theorem capTrace.map {K : ℝ≥0} (h : capTrace u x n c)
    (hu : Integrable u volume) (hg : LipschitzWith K g) :
    capTrace (fun y => g (u y)) x n (g c) := by
  have ht := Tendsto.const_mul (K:ℝ) h
  rw [mul_zero] at ht
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht
    (fun r => div_nonneg (integral_nonneg fun y => norm_nonneg _) measureReal_nonneg) ?_
  intro r
  simp only [← mul_div_assoc,← integral_const_mul]
  apply div_le_div_of_nonneg_right _ measureReal_nonneg
  refine integral_mono_of_nonneg (Eventually.of_forall fun _ => norm_nonneg _)
    ((cap_integrable hu x n c r).const_mul _) (Eventually.of_forall fun y => ?_)
  simpa only [dist_eq_norm] using hg.dist_le_mul (u y) c

theorem capTrace.zero (x n : E) : capTrace (fun _ => (0:F)) x n 0 := by
  simp [capTrace]

#print axioms capTrace.add
#print axioms capTrace.map
#print axioms capTrace.zero

end NonLocalLib.Kernel.Slicing
