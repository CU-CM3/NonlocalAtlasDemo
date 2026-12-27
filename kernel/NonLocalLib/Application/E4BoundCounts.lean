module

public import NonLocalLib.Application.E4BoundSmall
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# E4 · The measure of successive level sets halves in each dimension
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.E4.Bound
open MeasureTheory Filter Topology Set Metric
open Real
open scoped ENNReal NNReal Classical BigOperators

variable {p s σ a b β γ δ ε l k t r R H V K M F A C D Y d m Z N q : ℝ}
variable {i j : ℕ}

open NonLocalLib.Kernel E12Energy E1InteriorSupport E6Coercivity
open Caccioppoli PowerTest E1InteriorCutoff

variable {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] {μ : Measure E} [μ.IsAddHaarMeasure]
    {S T B Ω Ω' : Set E} {u w f v φ η : E → ℝ} {o x y : E}


def dyad (R : ℝ) (i : ℕ) := R*(1/2:ℝ)^i

theorem dyad_pos (hR : 0 < R) (i : ℕ) : 0 < dyad R i := by unfold dyad; positivity

theorem dyad_le (hR : 0 < R) (i : ℕ) : dyad R i ≤ R :=
  mul_le_of_le_one_right hR.le (pow_le_one₀ (by norm_num) (by norm_num))

theorem dyad_pow (hR : 0 < R) (a : ℝ) (i : ℕ) :
    (dyad R i)^a = R^a * ((1/2:ℝ)^a)^i := by
  rw [dyad,mul_rpow hR.le (by positivity), ← rpow_natCast_mul (by norm_num : (0:ℝ) ≤ 1/2),
    mul_comm (i:ℝ),rpow_mul_natCast (by norm_num : (0:ℝ) ≤ 1/2)]

theorem next_bound (hR : 0 < R) (hV : 0 < V) (hp : 0 < p)
    (h : R^σ * A ≤ m * massRatio N * V^p) (i : ℕ) :
    (dyad R i)^σ * A ≤ m * massRatio N ^ (i+1) * (V * jumpRatio N p σ ^ i)^p := by
  have hj := jump_pos N p σ
  have h₀ := mul_le_mul_of_nonneg_right h
    (show 0 ≤ ((1/2:ℝ)^σ)^i by positivity)
  rw [dyad_pow hR,mul_right_comm]
  refine h₀.trans_eq ?_
  rw [ratio_identity hp N,mul_pow,mul_rpow hV.le (by positivity),
    ← rpow_natCast_mul hj.le,mul_comm (i:ℝ),rpow_mul_natCast hj.le,
    pow_succ (massRatio _)]
  ring

omit [BorelSpace E] [FiniteDimensional ℝ E] in
theorem capacity_dyad (hR : 0 < R) (μ : Measure E) (i : ℕ) :
    capacity μ (dyad R i) = capacity μ R * massRatio (dim E)^i := by
  unfold capacity massRatio
  rw [dyad_pow hR,one_div,inv_rpow (by norm_num : (0:ℝ) ≤ 2),
    ← rpow_neg (by norm_num : (0:ℝ) ≤ 2)]
  ring

def amount (ν : Measure E) (p σ : ℝ) (v : E → ℝ) :=
  ∫ z, density p (dim E+σ) v z ∂ν.prod ν

theorem level_counts [IsFiniteMeasure (μ.restrict B)] (hp : 0 < p) (hs : 0 < σ)
    (hR : 0 < R) (hV : 0 < V) (hv : Measurable v)
    (hi : Integrable (pth p v) (μ.restrict B))
    (hJ : Integrable (density p (dim E+σ) v) ((μ.restrict B).prod (μ.restrict B)))
    (hgap : ∀ x, v x ≠ 0 → closedBall x R ⊆ B)
    (hm : count (μ.restrict B) v 0 ≤ capacity μ R)
    (he : R^σ * (rowFactor μ * amount (μ.restrict B) p σ v) ≤
      capacity μ R * massRatio (dim E) * V^p) (i : ℕ) :
    count (μ.restrict B) v (levels V (jumpRatio (dim E) p σ) i) ≤
      capacity μ R * massRatio (dim E)^i := by
  induction i with
  | zero => simpa [levels_zero] using hm
  | succ i ih =>
    have hj := jump_pos (dim E) p σ
    have hd := dyad_pos hR i
    have ht : 0 ≤ levels V (jumpRatio (dim E) p σ) i := by
      simpa only [levels_zero] using (levels_mono hV hj (Nat.zero_le i))
    have hc := level_moment hp hs hd hv hi hJ ht
      (fun x hx => (closedBall_subset_closedBall (dyad_le hR _)).trans (hgap x hx))
      (by rwa [capacity_dyad hR])
    rw [levels_next]
    apply (mul_le_mul_iff_left₀ (show 0 < (V * jumpRatio (dim E) p σ ^ i)^p by
      positivity)).mp
    exact (count_step hp hv hi ht (by positivity)).trans
      (hc.trans (next_bound hR hV hp he i))

#print axioms level_counts

end NonLocalLib.Application.E4.Bound
