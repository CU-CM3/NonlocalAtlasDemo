module

public import NonLocalLib.Application.G8VoidsNeighbors
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Uniform control of edges for a trial field flat at every label
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.G8.Voids
open MeasureTheory Filter Topology Set Metric
open Real
open scoped ENNReal NNReal Classical BigOperators

variable {E ι : Type*} [MeasurableSpace E] [MetricSpace E] [BorelSpace E]
    [Fintype ι] {z : ℕ → E} {L : ι → E} {g : ι → ℝ} {η : ℝ → ℝ}
    {μ : Measure E} {T : E → E} {u : E → ℝ}
    {d n : ℕ} {r : ℝ} {w : E → ℝ≥0∞} {M ζ : ℝ≥0∞} {x : E}

variable {D : Set E} {ρ : E → ℝ≥0∞} {ν : Measure E}
    {e : ℕ → ℝ} {cap : ℕ → ℝ≥0∞} {W : ℕ → E → ℝ≥0∞}
    {U : ℕ → E → ℝ} {C : ℝ≥0∞}

variable {v : E → ℝ} {γ : E → ℝ} {a b K : ℝ}

structure Profile (η : ℝ → ℝ) : Prop where
  near : ∀ t ∈ Icc (0:ℝ) 1, 1 ≤ η t
  vanishes : ∀ t > 2, η t = 0
  mono : AntitoneOn η (Ici 0)

/-- A comparison field only needs bounded weights where it actually
changes over an interacting pair. -/
structure Trial (L : ι → E) (g : ι → ℝ) (v : E → ℝ)
    (w : E → ℝ≥0∞) (r : ℝ) (C : ℝ≥0∞) (K : ℝ) : Prop where
  positive : 0 ≤ K
  bound : ∀ x y, |v y - v x| ≤ K * dist y x
  flat : ∀ i y, dist y (L i) ≤ 2*r → v y = g i
  active : ∀ x y, dist y x ≤ 2*r → v y ≠ v x → w x ≤ C

omit [MeasurableSpace E] [BorelSpace E] in
theorem beyond (h : Profile η) (hr : 0 < r) {y : E} (he : 2*r < dist y x)
    (w : E → ℝ≥0∞) (v : E → ℝ) : bond η r w v x y = 0 := by
  rw [bond,h.vanishes _ ((lt_div_iff₀ hr).mpr he),ENNReal.ofReal_zero,mul_zero,zero_mul]

omit [MeasurableSpace E] [BorelSpace E] in
theorem equal_cost {y : E} (he : v y = v x) (η : ℝ → ℝ) (r : ℝ) (w : E → ℝ≥0∞) :
    bond η r w v x y = 0 := by
  simp [bond,mismatch,he]

def edgeCost (η : ℝ → ℝ) (C : ℝ≥0∞) (K : ℝ) :=
  C * ENNReal.ofReal (η 0) * ENNReal.ofReal ((2*K)^2)

omit [MeasurableSpace E] [BorelSpace E] [Fintype ι] in
theorem Trial.edge (h : Trial L g v w r C K) (hη : Profile η)
    (hr : 0 < r) (x y : E) :
    bond η r w v x y ≤ edgeCost η C K * ENNReal.ofReal r ^ 2 *
      (closedBall x (2*r)).indicator (fun _ => (1:ℝ≥0∞)) y := by
  rcases le_or_gt (dist y x) (2*r) with hd|hd
  · rw [indicator_of_mem (mem_closedBall.mpr hd),mul_one]
    by_cases he : v y = v x
    · rw [equal_cost he]
      exact zero_le
    have hz : 0 ≤ dist y x/r := by positivity
    have hm := hη.mono (mem_Ici.mpr le_rfl) (mem_Ici.mpr hz) hz
    have hv : |v y - v x| ≤ 2*K*r :=
      (h.bound x y).trans ((mul_le_mul_of_nonneg_left hd h.positive).trans_eq (by ring))
    have hk := pow_le_pow_left₀ (abs_nonneg _) hv 2
    rw [sq_abs] at hk
    have hu := ENNReal.ofReal_le_ofReal hk
    rw [mul_pow,ENNReal.ofReal_mul (sq_nonneg _),ENNReal.ofReal_pow hr.le] at hu
    rw [edgeCost,mul_assoc (C * _)]
    exact mul_le_mul (mul_le_mul (h.active x y hd he) (ENNReal.ofReal_le_ofReal hm)
      zero_le zero_le) hu zero_le zero_le
  rw [beyond hη hr hd]
  exact zero_le

end NonLocalLib.Application.G8.Voids
