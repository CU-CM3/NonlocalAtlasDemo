module

public import NonLocalLib.Application.G7ProfileGraph
public import Mathlib.Analysis.Fourier.AddCircle
public import NonLocalLib.Application.G7Bandwidth
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# G7 · An explicit summable tail under (20)
-/

@[expose] public section
noncomputable section

namespace NonLocalLib.Application.G7.Endpoint

open MeasureTheory Filter Topology Metric Set
open scoped ENNReal NNReal RealInnerProductSpace Classical

open NonLocalLib.Kernel NonLocalLib.Application.G7.Calder Real

variable {h : ℝ} {n : ℕ}

theorem mesh_cost (hr : ready n h) : (count h:ℝ)+2 ≤ 7*n := by
  obtain ⟨hh,ht,hn,hl,hf⟩ := hr
  have he : 1 ≤ n*h := by
    have hp : h^5 ≤ h := pow_le_of_le_one hh.le ht (by decide)
    linarith [mul_le_mul_of_nonneg_left hp (Nat.cast_nonneg (α:=ℝ) n)]
  have hc : (count h:ℝ) ≤ 5*n :=
    (mul_le_mul_iff_left₀ hh).mp (by linarith [(mesh hh ht).2.2])
  linarith

theorem exp_cost (hr : ready n h) : exp (2-n*(h^2/1024)^2) ≤ 1/(n:ℝ)^5 := by
  obtain ⟨hh,ht,hn,hl,hf⟩ := hr
  have he := mul_le_mul_of_nonneg_left (show h^5 ≤ h^4 by
    rw [pow_succ]; exact mul_le_of_le_one_right (by positivity) ht)
    (Nat.cast_nonneg (α:=ℝ) n)
  calc
    _ ≤ exp (-(5 * log n)) := by apply exp_le_exp.mpr; linarith
    _ = 1/(n:ℝ)^5 := by
      rw [exp_neg,one_div,show (5:ℝ) = (↑(5:ℕ):ℝ) by norm_num,exp_natCast_mul,
        exp_log (by linarith : 0 < (n:ℝ))]

theorem inverse_square (hr : ready n h) : risk n h ≤ 1/(n:ℝ)^2 := by
  have hn := hr.2.2.1
  have hp : 0 < (n:ℝ) := by linarith
  unfold risk
  refine (mul_le_mul (mesh_cost hr) (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (exp_cost hr) (by norm_num)) (by positivity))
    (by positivity) (by positivity)).trans ?_
  field_simp
  linarith

end NonLocalLib.Application.G7.Endpoint
