module

public import NonLocalLib.Application.N16JacobiEdge
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Solving the recursion by explicit coefficients
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.N16.Jacobi
open MeasureTheory Filter Topology Set Metric
open Real
open scoped ENNReal NNReal Classical BigOperators

open scoped Real RealInnerProductSpace
open NonLocalLib.Kernel

variable {s t a b c d w p q x y z r R δ ε : ℝ} {i j k m n : ℕ}
variable {A B M C H L : ℝ} {F D : ℝ → ℝ}
variable {U V D₀ ρ : ℝ}

def initial (s : ℝ) (i : ℕ) := - (4:ℝ)^i * Gamma ((i:ℝ)-s) / (Nat.factorial (2*i) : ℝ)

def scale (s : ℝ) (j i : ℕ) := Gamma (s+j+1) / (Nat.factorial (j-i) : ℝ)

def lineTerm (s : ℝ) (j i : ℕ) (t b : ℝ) :=
  scale s j i * initial s i * b^(2*i) * t^(j-i)

def linePoly (s : ℝ) (j : ℕ) (t b : ℝ) := ∑ i ∈ Finset.range (j+1), lineTerm s j i t b

theorem base_gamma (hs : 0 < s) :
    -Gamma (-s) * Gamma (s+1) = beta s (1-s) := by
  rw [beta,show s+(1-s) = 1 by ring,Real.Gamma_one,div_one,show 1-s = -s+1 by ring,
    Real.Gamma_add_one (show -s ≠ 0 by linarith),Real.Gamma_add_one hs.ne']
  ring

theorem line_zero (hs : 0 < s) (t b : ℝ) : linePoly s 0 t b = beta s (1-s) := by
  simp [linePoly,lineTerm,initial,scale,← base_gamma hs]
  ring

theorem line_endpoint (hs : 0 < s) (hl : s < 1) (hj : 0 < j) (b : ℝ) :
    linePoly s j 0 b = total s (s+j) 0 b := by
  rw [linePoly,Finset.sum_range_succ]
  have he : ∑ i ∈ Finset.range j, lineTerm s j i 0 b = 0 := by
    refine Finset.sum_eq_zero fun i hi => ?_
    simp [lineTerm,zero_pow (Nat.sub_pos_of_lt (Finset.mem_range.mp hi)).ne']
  rw [he,zero_add,endpoint_beta hs hl hj,lineTerm,scale,initial,beta,
    show ((j:ℝ)-s)+(s+j+1) = ((2*j:ℕ):ℝ)+1 by push_cast;ring,Real.Gamma_nat_eq_factorial,
    Nat.sub_self,Nat.factorial_zero,Nat.cast_one,div_one,pow_zero,mul_one,mul_pow (2:ℝ) b (2*j),pow_mul (2:ℝ) 2 j]
  norm_num
  ring

theorem scale_succ (hs : 0 < s) (hi : i ≤ j) :
    scale s (j+1) i * ((j-i:ℕ)+1:ℝ) = (s+j+1)*scale s j i := by
  rw [scale,scale,show j+1-i = (j-i)+1 by omega,Nat.factorial_succ,Nat.cast_mul,Nat.cast_succ,
    Nat.cast_succ,← add_assoc,Real.Gamma_add_one (show s+(j:ℝ)+1 ≠ 0 by positivity)]
  have hn : 0 < ((j-i:ℕ)+1:ℝ) := by positivity
  field_simp

end NonLocalLib.Application.N16.Jacobi
