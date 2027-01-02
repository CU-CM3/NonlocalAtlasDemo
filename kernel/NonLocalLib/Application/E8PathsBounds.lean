module

public import NonLocalLib.Application.B7FlowTrace
public import NonLocalLib.Application.B7FlowEvolution
public import NonLocalLib.Application.B7FlowFactor
public import NonLocalLib.Kernel.MintyStepStair
public import NonLocalLib.Kernel.AscendingContract
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# E8 · Two time norm comparisons
-/

@[expose] public section
noncomputable section

namespace NonLocalLib.Application.E8.Paths

open MeasureTheory Filter Topology Metric Set
open scoped ENNReal NNReal RealInnerProductSpace Classical

open NonLocalLib.Application.B7.Flow
open NonLocalLib.Kernel NonLocalLib.Kernel.MintyStep

variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
    {F : X → X} {L : ℝ≥0} {K T : ℝ} {S : Set X} {x y : X}

omit [CompleteSpace X] in
theorem bounded (ht : 0 < T) (u : Paths T X) (hK : 0 ≤ K)
    (hu : ∀ᵐ t ∂clock T, ‖u t‖ ≤ K) : ‖u‖ ≤ Real.sqrt T * K := by
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow,Real.sq_sqrt ht.le,← (norm_sq_int u).2]
  have h := integral_mono_ae (norm_sq_int u).1 (integrable_const (μ := clock T) (K^2))
    (hu.mono fun t he => pow_le_pow_left₀ (norm_nonneg _) he 2)
  simpa [integral_const,clock,Measure.real,Real.volume_Ioc,ht.le] using h

omit [CompleteSpace X] in
theorem length (ht : 0 < T) (u : Paths T X) :
    (∫ t, ‖u t‖ ∂clock T) ≤ Real.sqrt T * ‖u‖ := by
  let w : Paths T ℝ := (Lp.memLp u).norm.toLp _
  have hw : ∀ᵐ t ∂clock T, w t = ‖u t‖ := (Lp.memLp u).norm.coeFn_toLp
  have hn : ‖w‖ ≤ ‖u‖ := by
    apply le_of_sq_le_sq _ (norm_nonneg _)
    rw [← (norm_sq_int w).2,← (norm_sq_int u).2]
    exact le_of_eq (integral_congr_ae (hw.mono fun _ h => by simp [h]))
  have hb : ‖fixed T (1:ℝ)‖ ≤ Real.sqrt T := by
    simpa using bounded ht (fixed T (1:ℝ)) zero_le_one
      ((fixed_ae (T := T) (1:ℝ)).mono fun _ h => by simp [h])
  have he : (∫ t, ‖u t‖ ∂clock T) = ⟪fixed T (1:ℝ),w⟫ := by
    rw [fixed_pair,Real.inner_apply,one_mul,total]
    exact (integral_congr_ae hw).symm
  rw [he]
  exact (real_inner_le_norm _ _).trans (mul_le_mul hb hn (norm_nonneg _) (Real.sqrt_nonneg _))

omit [CompleteSpace X] in
theorem past_le (ht : 0 < T) (u : Paths T X) (t : ℝ) :
    ‖past u t‖ ≤ Real.sqrt T * ‖u‖ :=
  (norm_integral_le_integral_norm _).trans
    ((setIntegral_le_integral (path_int u).norm (ae_of_all _ fun _ => norm_nonneg _)).trans
      (length ht u))

end NonLocalLib.Application.E8.Paths
