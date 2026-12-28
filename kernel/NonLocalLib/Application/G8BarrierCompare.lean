module

public import NonLocalLib.Application.G8BarrierOverlap
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Reducing (75) to a nonnegative real inequality with the original normalization
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.G8.Barrier
open MeasureTheory Filter Topology Set Metric
open Real
open scoped ENNReal NNReal Classical BigOperators

open Voids
variable {E ι : Type*} [MetricSpace E] [Fintype ι]
    {z : ℕ → E} {L : ι → E} {g : ι → ℝ} {η : ℝ → ℝ}
    {u : E → ℝ} {d n : ℕ} {r : ℝ} {w : E → ℝ≥0∞}
    {M ζ : ℝ≥0∞} {x y : E}

variable {m b k : ℝ}

theorem rows_real (hr : 0 < r) (hn : 0 < n) (hη : Profile η)
    {i j : Fin n ⊕ ι} (hi : node z L n i = x) (hj : node z L n j = y)
    (hk : 0 ≤ k) (hw : ENNReal.ofReal k ≤ w x) (hw' : ENNReal.ofReal k ≤ w y)
    {S : Set E} (hs : S ⊆ closedBall x r) (hs' : S ⊆ closedBall y r)
    (hm : 0 ≤ m) (hg : graph z L n d η r w u ≤ ENNReal.ofReal m) :
    hits z n S * (k * ((u x-u y)^2/2)) ≤ 2 * (m * ((n:ℝ)^2 * r^(d+2))) := by
  rw [graph,ENNReal.div_le_iff (by positivity) (by finiteness)] at hg
  have hh := (combined (u := u) hr hη hi hj hw hw' hs hs').trans
    (mul_le_mul_of_nonneg_left hg zero_le)
  apply (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp
  rw [ENNReal.ofReal_mul (hits_bounds z n S).1,ENNReal.ofReal_mul hk,
    ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 2),ENNReal.ofReal_mul hm,
    ENNReal.ofReal_mul (sq_nonneg _),ENNReal.ofReal_pow (by positivity),
    ENNReal.ofReal_pow hr.le]
  simpa using hh

theorem reduction {N ε K H D b M : ℝ} (hn : 0 < N) (he : 0 < ε)
    (hk : 0 ≤ K) (hc : b*N*ε^d ≤ H)
    (hr : H*(K*(D^2/2)) ≤ 2 * (M*(N^2 * ε^(d+2)))) :
    b*K*D^2 ≤ 4*M*N*ε^2 := by
  have hh := (mul_le_mul_of_nonneg_right hc
    (show 0 ≤ K * (D^2/2) by positivity)).trans hr
  apply le_of_mul_le_mul_left _ (show 0 < N * ε^d / 2 by positivity)
  rw [pow_add] at hh
  linarith only [hh]

end NonLocalLib.Application.G8.Barrier
