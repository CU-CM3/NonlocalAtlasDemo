module

public import NonLocalLib.Application.E4BoundChain
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# E1 · An auxiliary scale with increasing shrinkage

The initial threshold and contraction can be chosen independently of the source exponent. Only the required size of the source varies with it.
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.E1.Osc
open MeasureTheory Filter Topology Set Metric
open Real
open scoped ENNReal NNReal Classical BigOperators

variable {p s σ a b β γ δ ε l k t r R H V K M F A B C D Y d m Z N q : ℝ}
variable {i j : ℕ}

variable {c τ ρ U G W P X h z : ℝ}
open E4.Bound

def bend (N p : ℝ) : ℕ → ℝ
  | 0 => 1
  | n+1 => bend N p n * ((2:ℝ)^n)^(p/N)

def den (N p Z D : ℝ) (i : ℕ) := scale D i ^ Z * bend N p i

theorem bend_ge (hn : 0 < N) (hp : 0 < p) (i : ℕ) : 1 ≤ bend N p i := by
  induction i with
  | zero => exact le_rfl
  | succ i ih =>
    rw [bend]
    exact one_le_mul_of_one_le_of_one_le ih
      (one_le_rpow (one_le_pow₀ one_le_two) (div_pos hp hn).le)

theorem den_ge (hn : 0 < N) (hp : 0 < p) (hD : 1 ≤ D) (hZ : 1 ≤ Z)
    (i : ℕ) : scale D i ≤ den N p Z D i := by
  have hd := hD.trans (scale_ge (zero_lt_one.trans_le hD) i)
  have hz : scale D i ≤ (scale D i)^Z := by simpa using rpow_le_rpow_of_exponent_le hd hZ
  exact hz.trans (le_mul_of_one_le_right (zero_le_one.trans (hd.trans hz)) (bend_ge hn hp i))

theorem den_power (hn : 0 < N) (hp : 0 < p) (hD : 0 < D) (Z : ℝ) (i : ℕ) :
    den N p Z D (i+1) ^ N =
      den N p Z D i ^ N * ((2:ℝ)^Z)^N * ((2:ℝ)^i)^p := by
  have hs := hD.trans_le (scale_ge hD i)
  have hv := zero_lt_one.trans_le (bend_ge hn hp i)
  have h₁ : (((2:ℝ)^i)^(p/N))^N = ((2:ℝ)^i)^p := by
    rw [← rpow_mul (by positivity),div_mul_cancel₀ _ hn.ne']
  have he : den N p Z D (i+1) =
      den N p Z D i * (2:ℝ)^Z * ((2:ℝ)^i)^(p/N) := by
    rw [den,den,bend,scale_next,mul_rpow (by norm_num : (0:ℝ) ≤ 2) hs.le]
    ring
  have hd : 0 < den N p Z D i := mul_pos (by positivity) hv
  rw [he,mul_rpow (by positivity) (by positivity),mul_rpow hd.le (by positivity),h₁]

end NonLocalLib.Application.E1.Osc
