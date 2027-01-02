module

public import NonLocalLib.Application.A7BallPairing
public import NonLocalLib.Application.A7BallSchur
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# A7 · The even angular contribution costs at most four fifths
-/

@[expose] public section
noncomputable section

namespace NonLocalLib.Application.A7.Threshold

open MeasureTheory Filter Topology Metric Set
open scoped ENNReal NNReal RealInnerProductSpace Classical

open NonLocalLib.Kernel NonLocalLib.Kernel.Semigroup NonLocalLib.Application.A7.Fifth
open RadialMoment Jump.Square
open Real Module

variable {f : Space → ℝ}

theorem square_cont : Continuous (Function.uncurry squarePart) := by
  unfold Function.uncurry squarePart
  fun_prop

theorem square_parity (hf : MemLp f 2 μ) :
    bilinear squarePart f f = bilinear squarePart (evenPart f) (evenPart f) := by
  apply pair_parity square_cont (fun x y => by rw [squarePart,squarePart,real_inner_comm x y])
    (mem_one hf) (mem_one (even_mem hf))
  intro x
  apply integrate_even hf (by unfold squarePart; fun_prop)
  intro y
  rw [squarePart,squarePart,inner_neg_right,neg_sq]

theorem schur_total (hf : MemLp f 2 μ) :
    (∫ z, schur f z ∂μ.prod μ) = V/5 * power f := by
  rw [integral_prod _ (schur_int hf),power,← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with x
  change (∫ y, squarePart x y * (1/q y) * (q x * f x^2) ∂μ) = _
  rw [integral_mul_const,schur_row]
  ring

theorem schur_point {x y : Space} (hx : 0 < q x) (hy : 0 < q y) (f : Space → ℝ) :
    2*pair squarePart f f (x,y) ≤ schur f (x,y) + schur f (y,x) := by
  simp only [pair,squarePart,schur]
  rw [real_inner_comm y x]
  field_simp
  nlinarith only [mul_nonneg (sq_nonneg ⟪x,y⟫) (sq_nonneg (q x*f x-q y*f y))]

theorem square_bound (hf : MemLp f 2 μ) :
    bilinear squarePart f f ≤ V/5 * power f := by
  have h : (∫ z, 2*pair squarePart f f z ∂μ.prod μ) ≤
      ∫ z, schur f z + schur f z.swap ∂μ.prod μ := by
    refine integral_mono_ae ((pair_int square_cont (mem_one hf) (mem_one hf)).const_mul _)
      ((schur_int hf).add (schur_int hf).swap) ?_
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae regular,
      Measure.quasiMeasurePreserving_snd.ae regular] with z hx hy
    exact schur_point hx.1 hy.1 f
  have hs : Integrable (fun z => schur f z.swap) (μ.prod μ) := (schur_int hf).swap
  rw [integral_add (schur_int hf) hs,integral_prod_swap (schur f),
    schur_total hf,integral_const_mul,← (pair_fubini square_cont (mem_one hf) (mem_one hf)).2] at h
  linarith

end NonLocalLib.Application.A7.Threshold
