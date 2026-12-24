module

public import NonLocalLib.Kernel.LeastSquares
public import Mathlib.Basic.Real.Sign
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# G1 · Diagonal signal estimators and method noise

Buades, Coll and Morel (2005), PDF pp. 15–18 and 28. Real-valued
coordinates. Inverse synthesis is explicit, so no normalization of a
non-unit orthogonal basis is silently inferred. The equality case in a
threshold test is kept visible.
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.G1
open MeasureTheory ProbabilityTheory NonLocalLib.Kernel.LeastSquares Finset
open scoped ProbabilityTheory

variable {Ω I E : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    [Fintype I]

def diagonal (μ : Measure Ω) (s w : I → ℝ) (N : I → Ω → ℝ) (b : I → ℝ) :=
  ∑ i, w i * ∫ ω, (s i - b i * (s i + N i ω))^2 ∂μ

-- claim: G1-t3-2@1
/-- Theorem 3.2, (3.6)–(3.7) in coefficient space. Let w denote the
squared basis norms and assume the coefficient noise moments on p. 15.
For the sum of weighted squared errors derive the optimum and the exact
minimum; totalized division selects zero for an indeterminate coordinate.
An image-space identification of the risk requires the synthesis and
normalization convention to give this weighted sum. -/
theorem wiener (s w : I → ℝ) (hw : ∀ i, 0 ≤ w i) (σ : ℝ) (N : I → Ω → ℝ)
    (hN : ∀ i, MemLp (N i) 2 μ) (h0 : ∀ i, μ[N i] = 0)
    (hv : ∀ i, Var[N i;μ] = w i * σ^2) :
    let opt := fun i => gain (s i) (w i * σ^2)
    diagonal μ s w N opt = ∑ i, (w i)^2 * (s i)^2 * σ^2 / ((s i)^2 + w i * σ^2) ∧
      ∀ b : I → ℝ, diagonal μ s w N opt ≤ diagonal μ s w N b := by
  intro opt
  have eq : diagonal μ s w N opt =
      ∑ i, (w i)^2 * (s i)^2 * σ^2 / ((s i)^2 + w i * σ^2) := by
    unfold diagonal
    apply sum_congr rfl
    intro i _
    rw [component (hN i) (h0 i), hv i,
      excess _ _ _ (mul_nonneg (hw i) (sq_nonneg σ))]
    simp only [opt, sub_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      mul_zero, add_zero]
    ring
  refine ⟨eq, fun b => ?_⟩
  rw [eq]
  apply sum_le_sum
  intro i _
  rw [component (hN i) (h0 i), hv i, excess _ _ _ (mul_nonneg (hw i) (sq_nonneg σ)),
    mul_add]
  have hw' := hw i
  apply le_trans _ (le_add_of_nonneg_right (by positivity))
  exact le_of_eq (by ring)

#print axioms wiener

variable [AddCommGroup E] [Module ℝ E]

def synthesis (g : I → E) (a : I → ℝ) := ∑ i, a i • g i

theorem removed (g : I → E) (a b : I → ℝ) :
    synthesis g a - synthesis g b = ∑ i, (a i - b i) • g i := by
  simp only [synthesis, ← sum_sub_distrib, sub_smul]

def empirical (m v : ℝ) := max 0 ((v^2 - m^2) / v^2) * v

theorem empirical_residual {m : ℝ} (hm : 0 < m) (v : ℝ) :
    v - empirical m v = if |v| < m then v else m^2 * v / v^2 := by
  unfold empirical
  split
  · rename_i h
    have hn : v^2 - m^2 ≤ 0 := by nlinarith [sq_abs v, abs_nonneg v]
    rw [max_eq_left (div_nonpos_of_nonpos_of_nonneg hn (sq_nonneg v)), zero_mul, sub_zero]
  · rename_i h
    have hp : 0 < v^2 := by nlinarith [sq_abs v, abs_nonneg v]
    have hn : 0 ≤ v^2 - m^2 := by nlinarith [sq_abs v, abs_nonneg v]
    rw [max_eq_right (div_nonneg hn hp.le)]
    field_simp
    ring

-- claim: G1-t3-3@1
/-- Theorem 3.3. Exact empirical Wiener residual in a finite window
with positive threshold. The zero coefficient is included in the
low-amplitude branch. E may be the scalar value at the center pixel. -/
theorem window (g : I → E) (a : I → ℝ) {m : ℝ} (hm : 0 < m) :
    synthesis g a - synthesis g (fun i => empirical m (a i)) =
      (∑ i ∈ univ.filter (fun i => |a i| < m), a i • g i) +
        ∑ i ∈ univ.filter (fun i => m ≤ |a i|), (m^2 * a i / (a i)^2) • g i := by
  rw [removed, sum_filter, sum_filter, ← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  rw [empirical_residual hm]
  by_cases h : |a i| < m
  · simp [h, not_le.mpr h]
  · simp [h, le_of_not_gt h]

#print axioms window

-- claim: G1-t3-4@1
/-- Theorem 3.4. Hard threshold residual for a finite expansion.
The coefficient at the threshold is retained. This is an equality
of reconstructed signals in any real module. -/
theorem hard (g : I → E) (a : I → ℝ) (m : ℝ) :
    synthesis g a - synthesis g (fun i => if |a i| < m then 0 else a i) =
      ∑ i ∈ univ.filter (fun i => |a i| < m), a i • g i := by
  rw [removed, sum_filter]
  apply sum_congr rfl
  intro i _
  by_cases h : |a i| < m <;> simp [h]

#print axioms hard

-- claim: G1-t3-5@1
/-- Theorem 3.5 with an explicit no-tie hypothesis. The printed
sums use strict inequalities on both sides. For coefficients equal
in magnitude to the threshold, the soft rule also removes the entire
coefficient, so this calculation only covers the stated open cases. -/
theorem soft (g : I → E) (a : I → ℝ) (m : ℝ) (ht : ∀ i, |a i| ≠ m) :
    synthesis g a - synthesis g
      (fun i => if |a i| < m then 0 else a i - m * Real.sign (a i)) =
      (∑ i ∈ univ.filter (fun i => |a i| < m), a i • g i) +
        m • ∑ i ∈ univ.filter (fun i => m < |a i|), Real.sign (a i) • g i := by
  rw [removed, sum_filter, Finset.smul_sum, sum_filter, ← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  rcases (ht i).lt_or_gt with h | h
  · simp [h, h.not_gt]
  · simp [h, h.not_gt, mul_smul]

#print axioms soft

-- claim: G1-t5-7@1
/-- Theorem 5.7 in the equal-means setting used in the following
paragraph. The displayed centering by E[Y] is retained. The proof
requires finite second moments, positive predictor variance, and
E[X] = E[Y]. It does not cover unequal means. -/
theorem equalMeans {X Y : Ω → ℝ} (hx : MemLp X 2 μ) (hy : MemLp Y 2 μ)
    (he : μ[X] = μ[Y]) (hv : 0 < Var[X;μ]) (a b : ℝ) :
    (∫ ω, (Y ω - (μ[Y] + (cov[X,Y;μ] / Var[X;μ]) * (X ω - μ[Y])))^2 ∂μ) ≤
      ∫ ω, (Y ω - (a + b * X ω))^2 ∂μ := by
  let t := cov[X,Y;μ] / Var[X;μ]
  have heq : (fun ω => μ[Y] + t * (X ω - μ[Y])) =
      fun ω => (μ[Y] - t * μ[X]) + t * X ω := by
    funext ω
    rw [he]
    ring
  change (∫ ω, (Y ω - (fun x => μ[Y] + t * (X x - μ[Y])) ω)^2 ∂μ) ≤ loss μ X Y a b
  rw [heq, affine hx hy hv]
  exact le_trans (le_add_of_nonneg_right (sq_nonneg _))
    (le_add_of_nonneg_right (mul_nonneg hv.le (sq_nonneg _)))

#print axioms equalMeans

end NonLocalLib.Application.G1
