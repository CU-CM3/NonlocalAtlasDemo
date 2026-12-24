module

public import NonLocalLib.Application.C10
public import NonLocalLib.Application.C10BallDerivative
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

open MeasureTheory Filter Topology Set NonLocalLib.Kernel.Translation NonLocalLib.Kernel.Fractional Metric
open scoped RealInnerProductSpace ContDiff NNReal

noncomputable section

namespace NonLocalLib.Application.C10

open scoped FourierTransform Real

namespace Inversion

variable {n : ℕ} {s t : ℝ}

open Derivative

def witness (s : ℝ) (n : ℕ) := frac (1-s) (charField (unitBall n))

theorem ballHypotheses [NeZero n] (hs : 0 < s) (hs' : s < 1) :
    Measurable (charField (unitBall n)) ∧ Integrable (charField (unitBall n)) ∧
    Integrable (jump (1-s) (charField (unitBall n))) (volume.prod volume) := by
  obtain ⟨_,_,h⟩ := Balls.ballJumps (n:=n) (sub_pos.mpr hs') (by linarith)
  exact ⟨measurable_const.indicator measurableSet_ball,
    (integrable_indicator_iff measurableSet_ball).mpr (integrableOn_const measure_ball_lt_top.ne),
    (h 0 1 one_pos).1⟩

theorem witnessAction [NeZero n] (hs : 0 < s) (hs' : s < 1)
    {ψ : Space n → ℝ} (hd : ContDiff ℝ ∞ ψ) (hc : HasCompactSupport ψ) (v : Space n) :
    action s (witness s n) (fun x => ψ x • v) =
      -ratio n s * ∫ x in unitBall n, ordinary ψ v x := by
  obtain ⟨hm,hi,hj⟩ := ballHypotheses (n:=n) hs hs'
  have hrow := (smoothGradient hs hs' hd hc).2.1
  have he (x) : div s (fun y => ψ y • v) x = ⟪v,grad s ψ x⟫ := by
    change _ = ⟪v, ∫ z, increment s ψ x z⟫
    rw [← integral_inner (hrow x)]
    simp only [div,divergence,trace,← sub_smul,real_inner_smul_left,
      increment,NonLocalLib.Kernel.Translation.slope,real_inner_smul_right]
  unfold action witness
  simp only [he]
  rw [directional hs hs' hm hi hj hd hc,neg_mul]
  have hu : MeasurableSet (unitBall n) := measurableSet_ball
  rw [← integral_indicator hu]
  congr 2
  apply integral_congr_ae
  filter_upwards with x
  by_cases hx : x ∈ unitBall n <;> simp [charField,hx]

theorem witnessBV [NeZero n] (hs : 0 < s) (hs' : s < 1) :
    Integrable (witness s n) ∧ BddAbove (tests s (witness s n)) := by
  obtain ⟨hm,_,hj⟩ := ballHypotheses (n:=n) hs hs'
  have hi : Integrable (witness s n) := (radInt hm hj).integral_prod_left
  let C := ‖-ratio n s‖ * (2 * ((n:ℝ) * volume.real (unitBall n)))
  refine ⟨hi,∑ _i : Fin n, C,?_⟩
  rintro a ⟨φ,hd,hc,hb,rfl⟩
  let b := EuclideanSpace.basisFun (Fin n) ℝ
  let p := fun i x => ⟪φ x,b i⟫
  have hd' (i) : ContDiff ℝ ∞ (p i) := hd.inner ℝ contDiff_const
  have hc' (i) : HasCompactSupport (p i) :=
    hc.comp_left (g:=fun v => ⟪v,b i⟫) (by simp)
  let u := fun i x => p i x • b i
  have he : ∑ i, u i = φ := by
    funext x
    rw [Finset.sum_apply]
    simpa only [u,p,real_inner_comm (φ x)] using b.sum_repr' (φ x)
  have hsum := (actionSum hs hs' hi u (fun i => (hd' i).smul_const (b i))
    (fun i => (hc' i).smul_right (f':=fun _ => b i)) Finset.univ).2.2
  rw [he] at hsum
  have hh : (∫ x, witness s n x * div s φ x) ≤ ‖action s (witness s n) φ‖ := by
    rw [action,norm_neg,Real.norm_eq_abs]
    exact le_abs_self _
  rw [hsum] at hh
  refine hh.trans ((norm_sum_le _ _).trans (Finset.sum_le_sum ?_))
  intro i _
  have hv := b.orthonormal.1 i
  have hp (x) : ‖p i x‖ ≤ 1 := (norm_inner_le_norm (𝕜:=ℝ) (φ x) (b i)).trans
    (by rw [hv,mul_one]; exact hb x)
  rw [show u i = fun x => p i x • b i from rfl,witnessAction hs hs' (hd' i) (hc' i),norm_mul]
  exact mul_le_mul_of_nonneg_left (ballBound (hd' i) (hc' i) hp hv) (norm_nonneg _)

theorem witnessSingular [NeZero n] (hs : 0 < s) (hs' : s < 1) :
    ¬ WeakL1 s (witness s n) := by
  rintro ⟨_,g,hg⟩
  apply noDensity (unit n) (-ratio n s) (neg_ne_zero.mpr (ratioNegative hs hs').ne)
    (fun x => ⟪axis n,g x⟫) (hg.1.const_inner _)
  intro ψ hd hc
  rw [← witnessAction hs hs' hd hc,action,hg.2 (fun x => ψ x • axis n) (hd.smul contDiff_const)
    (hc.smul_right (f':=fun _ => axis n)),neg_neg]
  simp only [real_inner_smul_left]

-- claim: C10-t3-30@1
/-- Theorem 3.30, p. 29. In every positive dimension, S^{s,1} is
strictly contained in BV^s. The explicit witness is an unnormalised
fractional Laplacian of a unit ball indicator. Its test action is a
nonzero multiple of the ordinary boundary derivative. A volume
density would vanish off a sphere of measure zero, contradicting a
compactly supported coordinate test. -/
theorem strictSobolev [NeZero n] (hs : 0 < s) (hs' : s < 1) :
    {f : Space n → ℝ | WeakL1 s f} ⊂ {f | Integrable f ∧ BddAbove (tests s f)} := by
  refine ⟨?_,fun h => witnessSingular (n:=n) hs hs' (h (witnessBV hs hs'))⟩
  rintro f ⟨hi,g,hg⟩
  exact ⟨hi,(boundedTests (polarOfRepresentation hg)).1⟩

#print axioms strictSobolev

end Inversion

end NonLocalLib.Application.C10
