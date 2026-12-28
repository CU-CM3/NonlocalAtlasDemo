module

public import NonLocalLib.Application.G7IncrementMean
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Power counting for a vanishing first derivative at a fixed vertex
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.G7.Increment
open MeasureTheory Filter Topology Set Metric
open Real
open scoped ENNReal NNReal Classical BigOperators

variable {X E : Type*} [MeasurableSpace X] [MetricSpace E] [MeasurableSpace E]
    [BorelSpace E] {μ : Measure E} {P : Measure X}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure P]
    {Z : ℕ → X → E} {Φ : ℝ → ℝ} {f : E → ℝ} {p h A B C : ℝ}
    {x y : E} {n d : ℕ}

theorem critical_scale {s K : ℝ} (hp : 3 ≤ p) (hk : 0 ≤ K)
    (hh : 0 < h) (hh' : h ≤ 1) (hs : |s| ≤ K*h^2) :
    |s|^(p-2) * |s| ≤ K^(p-1) * h^(p+1) := by
  have he : 0 < p-1 := by linarith
  rw [← Real.rpow_add_one' (abs_nonneg s) (show p-2 + 1 ≠ 0 by linarith),
    show p-2+1 = p-1 by ring]
  apply (Real.rpow_le_rpow (abs_nonneg _) hs he.le).trans
  rw [Real.mul_rpow hk (sq_nonneg _),← Real.rpow_natCast_mul hh.le]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  exact Real.rpow_le_rpow_of_exponent_ge hh hh' (by norm_num; linarith)

omit [MeasurableSpace E] [BorelSpace E] in
theorem term_bound (hp : 3 ≤ p) (hh : 0 < h) (hh' : h ≤ 1)
    (hc : 0 ≤ C) (ha : 0 ≤ A)
    (hs : ∀ t ≥ 2, Φ t = 0) (hΦ : ∀ t ∈ Icc (0:ℝ) 2, |Φ t| ≤ A)
    (hf : ∀ y ∈ ball x (2*h), |f x-f y| ≤ C * (dist y x)^2) (y : E) :
    |term Φ f p h x y| ≤ (ball x (2*h)).indicator
      (fun _ => A * ((4*C)^(p-1) * h^(p+1))) y := by
  unfold term
  rw [dist_comm x y]
  by_cases hy : y ∈ ball x (2*h)
  · rw [indicator_of_mem hy,abs_mul,abs_mul,abs_of_nonneg
      (Real.rpow_nonneg (abs_nonneg _) _),mul_assoc]
    have hd := (mem_ball.mp hy).le
    have ht := hΦ (dist y x / h) ⟨by positivity,(div_le_iff₀ hh).mpr hd⟩
    have hu : |f x-f y| ≤ 4*C*h^2 :=
      (hf y hy).trans ((mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ dist_nonneg hd 2) hc).trans_eq (by ring))
    exact mul_le_mul ht (critical_scale hp (by positivity) hh hh' hu)
      (by positivity) ha
  rw [indicator_of_notMem hy,hs _ ((le_div_iff₀ hh).mpr
    (le_of_not_gt (mt mem_ball.mpr hy))),zero_mul,zero_mul,abs_zero]

end NonLocalLib.Application.G7.Increment
