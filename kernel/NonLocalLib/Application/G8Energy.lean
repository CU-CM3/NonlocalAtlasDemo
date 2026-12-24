module

public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli
public import Mathlib.Analysis.PSeries
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# G8 · Quadratic energy, common neighbours and summable tails

Calder and Slepčev, arXiv:1810.04351v2, PDF pp. 11–12, 23–25,
27–28 and 34–35. The retrieved PDF has a different checksum
from the archived file. These are related models only.
-/

public section
namespace NonLocalLib.Application.G8Energy
open MeasureTheory Real Filter Topology

-- claim: G8-t2-7@1
/-- Model with the density γρ² absorbed into μ. If two gradient
fields minimize energy against their midpoint, they agree a.e.
This does not remove distinct additive constants on components
or assert existence of the minimizers. -/
theorem equal_gradients {X E : Type*} [MeasurableSpace X] [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (μ : Measure X) (u v : X → E)
    (hu : Integrable (fun x => ‖u x‖^2) μ)
    (hv : Integrable (fun x => ‖v x‖^2) μ)
    (ha : Integrable (fun x => ‖u x+v x‖^2) μ)
    (hs : Integrable (fun x => ‖u x-v x‖^2) μ)
    (mu : (∫ x, ‖u x‖^2 ∂μ) ≤ (∫ x, ‖u x+v x‖^2 ∂μ)/4)
    (mv : (∫ x, ‖v x‖^2 ∂μ) ≤ (∫ x, ‖u x+v x‖^2 ∂μ)/4) :
    u =ᵐ[μ] v := by
  have h : (∫ x, ‖u x+v x‖^2 ∂μ) + (∫ x, ‖u x-v x‖^2 ∂μ) =
      2 * ((∫ x, ‖u x‖^2 ∂μ) + (∫ x, ‖v x‖^2 ∂μ)) := by
    rw [← integral_add ha hs, ← integral_add hu hv, ← integral_const_mul]
    exact integral_congr_ae (Eventually.of_forall fun x =>
      parallelogram_law_with_norm ℝ (u x) (v x))
  have hn : ∀ᵐ x ∂μ, 0 ≤ ‖u x-v x‖^2 := Eventually.of_forall fun _ => sq_nonneg _
  have hz := le_antisymm (show (∫ x, ‖u x-v x‖^2 ∂μ) ≤ 0 by linarith)
    (integral_nonneg_of_ae hn)
  filter_upwards [(integral_eq_zero_iff_of_nonneg_ae hn hs).mp hz] with x hx
  exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hx))

#print axioms equal_gradients

-- claim: G8-t4-1@1
/-- Common-neighbour estimate for (79). Bound the squared gap by
the sum of both edge energies over every shared neighbour. Assume
the common-neighbour count and a lower bound w on both edge weights.
No sampling probability or global connectedness is inferred. -/
theorem local_square {I : Type*} (K : Finset I) (u a b : I → ℝ)
    {x y w M E : ℝ} (hw : 0 < w) (hm : 0 < M)
    (hk : M ≤ K.card) (ha : ∀ i ∈ K, w ≤ a i) (hb : ∀ i ∈ K, w ≤ b i)
    (he : (∑ i ∈ K, (a i * (x-u i)^2 + b i * (y-u i)^2)) ≤ E) :
    (x-y)^2 ≤ 2*E/(M*w) := by
  have h (i : I) (hi : i ∈ K) : w * (x-y)^2 ≤
      2 * (a i * (x-u i)^2 + b i * (y-u i)^2) := by
    linarith [mul_nonneg hw.le (sq_nonneg (x+y-2*u i)),
      mul_le_mul_of_nonneg_right (ha i hi) (sq_nonneg (x-u i)),
      mul_le_mul_of_nonneg_right (hb i hi) (sq_nonneg (y-u i))]
  have H := Finset.sum_le_sum h
  rw [Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum] at H
  rw [le_div_iff₀ (by positivity)]
  linarith [mul_le_mul_of_nonneg_right hk (show 0 ≤ w * (x-y)^2 by positivity)]

#print axioms local_square

-- claim: G8-t4-5@1
/-- Deterministic error in the mixed moment from the symmetric
weight on p. 24. Here u,v are increments of γ and the test,
p,q their linear approximations, and A,B uniform remainder bounds.
The estimate uses only finite weights. No kernel-ball cancellation,
density regularity or probabilistic event is asserted. -/
theorem mixed_moment {I : Type*} (K : Finset I) (w u v p q : I → ℝ)
    {A B P Q : ℝ} (hw : ∀ i ∈ K, 0 ≤ w i)
    (hA : 0 ≤ A)
    (hu : ∀ i ∈ K, |u i-p i| ≤ A) (hv : ∀ i ∈ K, |v i-q i| ≤ B)
    (hp : ∀ i ∈ K, |p i| ≤ P) (hq : ∀ i ∈ K, |q i| ≤ Q) :
    |(∑ i ∈ K, w i * (u i*v i)) - ∑ i ∈ K, w i * (p i*q i)| ≤
      (∑ i ∈ K, w i) * (A*B + A*Q + P*B) := by
  rw [← Finset.sum_sub_distrib, Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum ?_)
  intro i hi
  rw [← mul_sub, abs_mul, abs_of_nonneg (hw i hi)]
  apply mul_le_mul_of_nonneg_left _ (hw i hi)
  rw [show u i*v i - p i*q i = (u i-p i)*(v i-q i) + (u i-p i)*q i + p i*(v i-q i)
    by ring]
  refine (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add ?_ ?_)) ?_)
  · rw [abs_mul]
    exact mul_le_mul (hu i hi) (hv i hi) (abs_nonneg _) hA
  · rw [abs_mul]
    exact mul_le_mul (hu i hi) (hq i hi) (abs_nonneg _) hA
  · rw [abs_mul]
    exact mul_le_mul (hp i hi) (hv i hi) (abs_nonneg _) ((abs_nonneg _).trans (hp i hi))

#print axioms mixed_moment

-- claim: G8-ta-3@1
/-- Upper-bound model at the scale ℓₙ in (83). A summable
quadratic probability tail for a sequence of displacement costs
implies the a.s. eventual upper bound. This does not construct
transport maps or prove a lower displacement estimate. -/
theorem almost_sure {X : Type*} [MeasurableSpace X] (μ : Measure X)
    (D : ℕ → X → ℝ) (ℓ : ℕ → ℝ) (K C : ℝ)
    (hp : ∀ n, μ {x | K * ℓ n < D n x} ≤
      ENNReal.ofReal (C * (1 / ((n:ℝ) + 1)^2))) :
    ∀ᵐ x ∂μ, ∀ᶠ n in atTop, D n x ≤ K * ℓ n := by
  have h : Summable (fun n : ℕ => 1 / ((n:ℝ) + 1)^2) := by
    simpa only [Nat.cast_add, Nat.cast_one] using
      (summable_nat_add_iff 1).mpr (summable_one_div_nat_pow.mpr (by decide : 1 < 2))
  have hz := (h.mul_left C).tsum_ofReal_ne_top
  have hh := ae_eventually_notMem (μ := μ) (s := fun n => {x | K * ℓ n < D n x})
    (ne_top_of_le_ne_top hz (tsum_le_tsum hp))
  filter_upwards [hh] with x hx
  exact hx.mono fun n hn => le_of_not_gt hn

#print axioms almost_sure

end NonLocalLib.Application.G8Energy
