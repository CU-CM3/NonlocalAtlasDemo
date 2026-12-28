module

public import NonLocalLib.Application.E7FifthExponential
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# E7 · A quadratic-contact estimate uniform down to the front

Caffarelli and Vázquez, arXiv:1001.0410v2 (2010), pp. 10–25.
Use both sides of (4.12) and (4.14) together. When the two
coefficients are nonnegative we may insert both touching inequalities.
Otherwise kv ≤ c|g|, which compensates the missing length in the
transport term. This avoids dividing by the distance to the front.
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.E7Fifth
open MeasureTheory Filter Topology Set Metric Module Real
open E12Energy
open scoped NNReal ENNReal RealInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] [Nontrivial E]
    {a b c d k s r T t A B C L D M η δ μ α β : ℝ}
    {x y z e : E} {u : E → ℝ} {U : ℝ → E → ℝ}

variable {R l : ℝ} {S : Set E} {W : ℝ → E → ℝ}

variable {v g p q h w H ρ σ ℓ m : ℝ} {G : E → ℝ}

def pairCost (c k : ℝ) := 8*k + 24*c + 16*c^2/k

theorem cost_both (hc : 0 < c) (hk : 0 < k) : 4*(k+c) ≤ pairCost c k := by
  unfold pairCost
  linarith only [hc,hk,show 0 ≤ 16*c^2/k by positivity]

theorem front_near (hc : 0 < c) (hk : 0 < k) (hL : 0 < L)
    (ht : t ∈ Icc (0:ℝ) 1) (hμ : μ ∈ Icc (0:ℝ) v)
    (hv : v ≤ H) (hH : H ≤ 2*L) (hg : |g| ≤ 2*H*t)
    (hp : 0 ≤ p) (hq : 0 ≤ q)
    (h₁ : p-v ≤ g + 2*L*t^2) (h₂ : q-v ≤ -g + 2*L*t^2) :
    pair c k μ v g p q ≤ pairCost c k * L * H * t^2 := by
  have ht₀ := ht.1
  have hv₀ := hμ.1.trans hμ.2
  have hH₀ := hv₀.trans hv
  have hA : v+μ ≤ 2*H := by linarith only [hμ.2,hv]
  have hB : g^2 ≤ 8*L*H*t^2 := by
    have hsq : g^2 ≤ (2*H*t)^2 :=
      sq_le_sq.mpr (by rwa [abs_of_nonneg (by positivity : 0 ≤ 2*H*t)])
    linarith only [hsq,mul_le_mul_of_nonneg_right hH (by positivity : 0 ≤ H*t^2)]
  have hCt : 0 ≤ 16*c^2/k*L*H*t^2 := by positivity
  unfold pair pairCost
  rcases le_total (c*|g|) (k*v) with hj|hj
  · have h' : |c*g| ≤ k*(v+μ) := by
      rw [abs_mul,abs_of_pos hc]
      exact hj.trans (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right hμ.1) hk.le)
    have hplus : 0 ≤ k*(v+μ)+c*g := by linarith only [neg_le_abs (c*g),h']
    have hminus : 0 ≤ k*(v+μ)-c*g := sub_nonneg.mpr ((le_abs_self _).trans h')
    linarith only [mul_le_mul_of_nonneg_left h₁ hplus,
      mul_le_mul_of_nonneg_left h₂ hminus,
      mul_le_mul_of_nonneg_right hA (by positivity : 0 ≤ k*L*t^2),
      mul_le_mul_of_nonneg_left hB hc.le,hCt,show 0 ≤ c*L*H*t^2 by positivity]
  have hs : p+q-2*v ≤ 4*L*t^2 := by linarith only [h₁,h₂]
  have hpq : g*(p-q) ≤ 2*H*t*(2*v+4*L*t^2) := by
    apply (le_abs_self _).trans
    rw [abs_mul]
    exact mul_le_mul hg ((abs_sub p q).trans (show |p|+|q| ≤ 2*v+4*L*t^2 by
      rw [abs_of_nonneg hp,abs_of_nonneg hq]
      linarith only [hs])) (abs_nonneg _) (by positivity)
  have hj' : k*v ≤ 2*c*H*t := by
    linarith only [hj,mul_le_mul_of_nonneg_left hg hc.le]
  have hC : 4*c*H*t*v ≤ 16*c^2/k*L*H*t^2 := by
    apply le_of_mul_le_mul_left _ hk
    rw [show k * (16*c^2/k*L*H*t^2) = 16*c^2*L*H*t^2 by field_simp]
    linarith only [mul_le_mul_of_nonneg_right hj' (by positivity : 0 ≤ c*H*t),
      mul_le_mul_of_nonneg_right hH (by positivity : 0 ≤ c^2*H*t^2)]
  have hvμ : 0 ≤ v+μ := add_nonneg hv₀ hμ.1
  linarith only [mul_le_mul_of_nonneg_left hs (mul_nonneg hk.le hvμ),
    mul_le_mul_of_nonneg_right hA (by positivity : 0 ≤ k*L*t^2),
    mul_le_mul_of_nonneg_left hpq hc.le,hC,
    mul_le_mul_of_nonneg_right ht.2 (by positivity : 0 ≤ c*L*H*t^2),
    show 0 ≤ c*L*H*t^2 by positivity]

theorem front_far (hc : 0 < c) (hk : 0 < k) (ht : 1 ≤ t)
    (hμ : μ ∈ Icc (0:ℝ) v) (hv : v ≤ H) (hg : |g| ≤ 2*H*t)
    (hp : 0 ≤ p) (hq : 0 ≤ q) :
    pair c k μ v g p q ≤ 2*(k+c)*H*t*(p+q) := by
  have hv₀ := hμ.1.trans hμ.2
  have hH₀ := hv₀.trans hv
  have ht₀ := zero_le_one.trans ht
  have hA : v+μ ≤ 2*H*t := by
    linarith only [hμ.2,hv,le_mul_of_one_le_right hH₀ ht]
  have hB : g*(p-q) ≤ 2*H*t*(p+q) := by
    apply (le_abs_self _).trans
    rw [abs_mul]
    exact mul_le_mul hg ((abs_sub _ _).trans (by rw [abs_of_nonneg hp,abs_of_nonneg hq]))
      (abs_nonneg _) (by positivity)
  unfold pair
  have hvμ : 0 ≤ v+μ := add_nonneg hv₀ hμ.1
  linarith only [mul_le_mul_of_nonneg_left hB hc.le,
    mul_le_mul_of_nonneg_right hA (by positivity : 0 ≤ k*(p+q)),
    show 0 ≤ k*(v+μ)*v by positivity]

#print axioms front_near
#print axioms front_far

end NonLocalLib.Application.E7Fifth
