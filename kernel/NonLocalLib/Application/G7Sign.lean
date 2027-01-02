module

public import NonLocalLib.Application.G7ProfileGraph
public import Mathlib.Analysis.Fourier.AddCircle
public import NonLocalLib.Application.G7Trig
public import NonLocalLib.Application.G7IncrementResults
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.MeasureTheory.Group.Integral

/-!
# G7 · An independent sign check on the genuine iid expectation at p = 4
-/

@[expose] public section
noncomputable section

namespace NonLocalLib.Application.G7.Endpoint

open MeasureTheory Filter Topology Metric Set
open scoped ENNReal NNReal RealInnerProductSpace Classical

open NonLocalLib.Kernel NonLocalLib.Application.G7.Calder Real

def observation (h : ℝ) := Increment.term Φ trigCircle 4 h 0

theorem observation_value (h : ℝ) (x : UnitAddCircle) :
    observation h x = -(Φ (‖x‖ / h)) * (trigCircle x)^3 := by
  unfold observation Increment.term
  rw [trig_zero,zero_sub,dist_zero_left,abs_neg,show (4:ℝ)-2=2 by norm_num,
    Real.rpow_two,sq_abs]
  ring

theorem cubes {a b : ℝ} (h : 0 ≤ a+b) : 0 ≤ a^3+b^3 := by
  have he : 0 ≤ a^2-a*b+b^2 := by nlinarith [sq_nonneg (a-b),sq_nonneg a,sq_nonneg b]
  linarith only [mul_nonneg h he]

theorem paired_sign (h : ℝ) (x : UnitAddCircle) :
    observation h x + observation h (-x) ≤ 0 := by
  rw [observation_value,observation_value,norm_neg,← mul_add]
  exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (phi_nonneg _)) (cubes (pair_sign _))

theorem mean_nonpos (h : ℝ) : (∫ y, observation h y ∂law) ≤ 0 := by
  have hi : Integrable (observation h) law :=
    Increment.compact_integrable smooth.continuous trig_cts (by norm_num : (3:ℝ) ≤ 4) h 0
  have hn : Integrable (fun y => observation h (-y)) law := hi.comp_neg
  have he := integral_nonpos (μ:=law) (f:=fun y => observation h y + observation h (-y))
    (fun y => paired_sign h y)
  rw [integral_add hi hn,integral_neg_eq_self] at he
  linarith

theorem law_at (j : ℕ) : MeasurePreserving (fun x : Sequence => x j) iid law :=
  (measurePreserving_eval (fun _ : Fin (j+1) => law) (Fin.last j)).comp (marginal (j+1))

def actual (h : ℝ) (n : ℕ) :=
  ∫ x, Increment.operator x n Φ trigCircle 4 h 0 ∂iid

theorem negative_side (h : ℝ) (n : ℕ) : actual h n ≤ 0 := by
  have hi := Increment.compact_integrable (μ:=law) smooth.continuous trig_cts
    (by norm_num : (3:ℝ) ≤ 4) h 0
  have he := Increment.expectation (Z:=fun j (x : Sequence) => x j) law_at hi n
  have he' : actual h n = n * ∫ y, observation h y ∂law := he
  rw [he']
  exact mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg n) (mean_nonpos h)

end NonLocalLib.Application.G7.Endpoint
