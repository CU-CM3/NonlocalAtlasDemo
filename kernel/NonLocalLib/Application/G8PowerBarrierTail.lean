module

public import NonLocalLib.Application.G8DebiasStatement
public import NonLocalLib.Application.G8PowerBarrierCounts
public import NonLocalLib.Application.G8PowerBarrierSampling
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# G8 · the probability cost in a single exponential
-/

@[expose] public section
noncomputable section

namespace NonLocalLib.Application.G8.PowerBarrier

open MeasureTheory Filter Topology Metric Set
open scoped ENNReal NNReal RealInnerProductSpace Classical

open NonLocalLib.Application.G7Moments NonLocalLib.Application.G7Taylor
open NonLocalLib.Application.G7Radial

variable {d : ℕ} {o x y : Vec d} {r h β α p s : ℝ}

open Voids

variable {ι : Type*} {L : ι → Vec d} {i : ι} {g : ι → ℝ}
    {η : ℝ → ℝ} {γ f u : Vec d → ℝ} {R b B F D K δ : ℝ} {ζ : ℝ≥0∞}
    {n : ℕ} {z : ℕ → Vec d}

def cost (n d : ℕ) (J c h : ℝ) :=
  n * Real.exp (-(n*h^d)) + J*Real.exp (-(c*n*h^d)) + Debias.miss n d h 1

def coefficient (d : ℕ) (J : ℝ) :=
  1 + J + (Fintype.card (Index d):ℝ)*2*Real.exp 2

theorem compress {J c : ℝ} (hJ : 0 ≤ J) (hc : 0 < c) (hh : 0 < h) (hh' : h ≤ 1)
    (hn : 0 < n) (d : ℕ) :
    cost n d J c h ≤ coefficient d J * n * Real.exp (-(min 1 c*n*h^(d+2))) := by
  let t := Real.exp (-(min 1 c*n*h^(d+2)))
  have h1 : 1 ≤ (n:ℝ) := by exact_mod_cast hn
  have ht : 0 < t := Real.exp_pos _
  have hp : h^(d+2) ≤ h^d := pow_le_pow_of_le_one hh.le hh' (by omega)
  have ha : min 1 c*n*h^(d+2) ≤ 1*n*h^d :=
    mul_le_mul (mul_le_mul_of_nonneg_right (min_le_left _ _) (by positivity)) hp
      (by positivity) (by positivity)
  have hb : min 1 c*n*h^(d+2) ≤ c*n*h^d :=
    mul_le_mul (mul_le_mul_of_nonneg_right (min_le_right _ _) (by positivity)) hp
      (by positivity) (by positivity)
  have ht₁ : Real.exp (-(n*h^d)) ≤ t := Real.exp_le_exp.mpr (by linarith)
  have ht₂ : Real.exp (-(c*n*h^d)) ≤ t := Real.exp_le_exp.mpr (by linarith)
  have ht₃ : Real.exp (2-n*h^d*(1*h)^2) ≤ Real.exp 2*t := by
    unfold t
    rw [← Real.exp_add,Real.exp_le_exp,pow_add]
    have hi := mul_le_mul_of_nonneg_right (min_le_left (1:ℝ) c)
      (show 0 ≤ n*h^d*h^2 by positivity)
    linarith only [hi]
  have ht₄ : J*Real.exp (-(c*n*h^d)) ≤ J*n*t := by
    have hn' : J ≤ J*n := by simpa using mul_le_mul_of_nonneg_left h1 hJ
    exact mul_le_mul hn' ht₂ (Real.exp_pos _).le (by positivity)
  unfold cost Debias.miss coefficient
  have h₃ := mul_le_mul_of_nonneg_left ht₃
    (show 0 ≤ (Fintype.card (Index d):ℝ)*n*2 by positivity)
  change _ ≤ _ * t
  linarith only [mul_le_mul_of_nonneg_left ht₁ (Nat.cast_nonneg n),ht₄,h₃]

end NonLocalLib.Application.G8.PowerBarrier
