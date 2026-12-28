module

public import NonLocalLib.Application.E12Energy
public import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# E7 · A two-sided estimate at a pressure contact

Caffarelli and Vázquez, arXiv:1001.0410v2 (2010), pp. 10–20.
Combine the transport term (4.12) with the symmetric pressure Laplacian
(4.14) before taking upper bounds. The singular linear increments cancel.
In the exterior it is enough to use the conserved L¹ mass.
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

/-- The denominator in (4.12) and (4.14) is |y|^(n+2−2s). -/
def order (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] (s : ℝ) :=
  (finrank ℝ E:ℝ)+2-2*s

def nearCost (c k d : ℝ) := 4*k*d + 2*c*d^2

def farCost (α c k d r : ℝ) := 2*k*r^(-α) + c*d*r^(1-α)

def pair (c k μ v g l h : ℝ) :=
  k*(v+μ)*(l+h-2*v) + c*g*(l-h)

theorem pair_near {v g l h w : ℝ} (hc : 0 < c) (hk : 0 < k)
    (hd : 0 < d) (hv : 0 < v) (hL : v ≤ L) (hμ : μ ∈ Icc (0:ℝ) v)
    (hw : 0 ≤ w) (hr : c*d*w ≤ k) (hg : |g| ≤ d*v*w)
    (h₁ : l-v ≤ g + d*v*w^2) (h₂ : h-v ≤ -g + d*v*w^2) :
    pair c k μ v g l h ≤ v * (nearCost c k d * L * w^2) := by
  have hg' : |c*g| ≤ k*(v+μ) := by
    rw [abs_mul,abs_of_pos hc]
    calc
      _ ≤ c*(d*v*w) := mul_le_mul_of_nonneg_left hg hc.le
      _ = c*d*w*v := by ring
      _ ≤ k*v := mul_le_mul_of_nonneg_right hr hv.le
      _ ≤ k*(v+μ) := mul_le_mul_of_nonneg_left (le_add_of_nonneg_right hμ.1) hk.le
  have hp : 0 ≤ k*(v+μ)+c*g := by linarith only [neg_le_abs (c*g),hg']
  have hn : 0 ≤ k*(v+μ)-c*g := sub_nonneg.mpr ((le_abs_self _).trans hg')
  have hsq : g^2 ≤ (d*v*w)^2 := sq_le_sq.mpr (by rwa [abs_of_nonneg (by positivity :
      0 ≤ d*v*w)])
  calc
    _ ≤ 2*(k*(v+μ)*(d*v*w^2))+2*c*g^2 := by
      unfold pair
      linarith only [mul_le_mul_of_nonneg_left h₁ hp,mul_le_mul_of_nonneg_left h₂ hn]
    _ ≤ nearCost c k d * v^2 * w^2 := by
      unfold nearCost
      linarith only [mul_le_mul_of_nonneg_left hsq hc.le,
        mul_le_mul_of_nonneg_right hμ.2 (by positivity : 0 ≤ k*d*v*w^2)]
    _ ≤ _ := by
      have h := mul_le_mul_of_nonneg_right hL (by unfold nearCost; positivity :
        0 ≤ nearCost c k d*v*w^2)
      linarith only [h]

theorem pair_far {v g l h w : ℝ} (hc : 0 < c) (hk : 0 < k)
    (hd : 0 < d) (hv : 0 < v) (hμ : μ ∈ Icc (0:ℝ) v) (hr : 0 < r)
    (ha : 1 ≤ α) (hw : r ≤ w) (hg : |g| ≤ d*v*w) (hl : 0 ≤ l) (hh : 0 ≤ h) :
    w^(-α) * pair c k μ v g l h ≤ v * (farCost α c k d r * (l+h)) := by
  have hw' := hr.trans_le hw
  have ht : pair c k μ v g l h ≤ (2*k + c*d*w)*v*(l+h) := by
    have hm : g*(l-h) ≤ d*v*w*(l+h) := by
      linarith only [mul_le_mul_of_nonneg_right ((le_abs_self g).trans hg) hl,
        mul_le_mul_of_nonneg_right ((neg_le_abs g).trans hg) hh]
    have hμ₀ := hμ.1
    unfold pair
    linarith only [mul_le_mul_of_nonneg_left hm hc.le,
      mul_le_mul_of_nonneg_right hμ.2 (by positivity : 0 ≤ k*(l+h)),
      show 0 ≤ k*(v+μ)*v by positivity]
  have he : w^(-α)*(2*k+c*d*w) ≤ farCost α c k d r := by
    rw [mul_add,farCost,show (1:ℝ)-α = -α+1 by ring, Real.rpow_add_one hr.ne']
    have h₀ := Real.rpow_le_rpow_of_nonpos hr hw (by linarith : -α ≤ 0)
    have h₁ := Real.rpow_le_rpow_of_nonpos hr hw (by linarith : -α+1 ≤ 0)
    rw [Real.rpow_add_one hr.ne',Real.rpow_add_one hw'.ne'] at h₁
    linarith only [mul_le_mul_of_nonneg_left h₀ hk.le,
      mul_le_mul_of_nonneg_left h₁ (mul_pos hc hd).le]
  refine (mul_le_mul_of_nonneg_left ht (by positivity : 0 ≤ w^(-α))).trans ?_
  linarith only [mul_le_mul_of_nonneg_right he (by positivity : 0 ≤ v*(l+h))]

theorem exponential_int (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] [Nontrivial E]
    (ha : 0 < a) : Integrable (fun x : E => Real.exp (-a*‖x‖)) := by
  rw [integrable_fun_norm_addHaar (volume : Measure E) (f:=fun t => Real.exp (-a*t))]
  simpa only [smul_eq_mul,Real.rpow_natCast,Real.rpow_one] using
    integrableOn_rpow_mul_exp_neg_mul_rpow (lt_of_lt_of_le (by norm_num) (Nat.cast_nonneg _) : (-1:ℝ) < ((finrank ℝ E-1:ℕ):ℝ))
      (show (0:ℝ) < 1 from one_pos) ha

#print axioms pair_near
#print axioms pair_far

end NonLocalLib.Application.E7Fifth
