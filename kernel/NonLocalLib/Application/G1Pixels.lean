module

public import Mathlib.Probability.Moments.Variance
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# G1 · Noise from independent pixels

Buades, Coll and Morel, SIAM MMS 4 (2005), pp. 495–496.
The pixel coefficients here are deterministic. In particular,
selecting a tangent from the input noise itself is not allowed.
-/

public section
namespace NonLocalLib.Application.G1Pixels
open Finset MeasureTheory ProbabilityTheory Real
open scoped ProbabilityTheory

variable {Ω ι : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {N : ι → Ω → ℝ} {s : Finset ι} {σ : ℝ}

theorem pixel_variance (w : ι → ℝ)
    (h : ∀ i ∈ s, MemLp (N i) 2 P)
    (ind : Set.Pairwise (s : Set ι) fun i j => IndepFun (N i) (N j) P)
    (var : ∀ i ∈ s, variance (N i) P = σ^2) :
    variance (∑ i ∈ s, fun ω => w i * N i ω) P = (∑ i ∈ s, w i ^ 2) * σ^2 := by
  have hp : Set.Pairwise (s : Set ι) (fun i j =>
      IndepFun (fun ω => w i * N i ω) (fun ω => w j * N j ω) P) := by
    intro i hi j hj ne
    exact (ind hi hj ne).comp (φ := fun x => w i*x) (ψ := fun y => w j*y)
      (measurable_const.mul measurable_id) (measurable_const.mul measurable_id)
  rw [IndepFun.variance_sum (fun i hi => (h i hi).const_mul (w i)) hp, Finset.sum_mul]
  refine sum_congr rfl fun i hi => ?_
  rw [variance_const_mul, var i hi]

-- claim: G1-t2-2@1
/-- Theorem 2.2 for a finite set of pixels with cell averages G.
Compute variance exactly under pairwise independence and transfer
an absolute quadrature discrepancy for the squared averages to the
claimed noise level, including the 8π factor. Convergence of the
quadrature as the scale ratio increases remains to be shown. -/
theorem gaussian_variance (G : ι → ℝ) (ε h δ : ℝ)
    (hi : ∀ i ∈ s, MemLp (N i) 2 P)
    (ind : Set.Pairwise (s : Set ι) fun i j => IndepFun (N i) (N j) P)
    (var : ∀ i ∈ s, variance (N i) P = σ^2)
    (quad : |ε^2 * (∑ i ∈ s, G i ^ 2) - 1/(8*π*h^2)| ≤ δ) :
    |variance (∑ i ∈ s, fun ω => (ε^2 * G i) * N i ω) P - ε^2 * σ^2 / (8*π*h^2)|
      ≤ ε^2 * σ^2 * δ := by
  rw [pixel_variance (fun i => ε^2 * G i) hi ind var]
  simp only [mul_pow, ← Finset.mul_sum]
  rw [show (ε^2)^2 * (∑ i ∈ s, G i ^ 2) * σ^2 - ε^2*σ^2/(8*π*h^2) =
      ε^2*σ^2 * (ε^2 * (∑ i ∈ s, G i ^ 2) - 1/(8*π*h^2)) by ring,
    abs_mul, abs_of_nonneg (mul_nonneg (sq_nonneg ε) (sq_nonneg σ))]
  exact mul_le_mul_of_nonneg_left quad (by positivity)

#print axioms gaussian_variance

-- claim: G1-t2-4@1
/-- Directional filtering on a deterministic line. Assume the cell
Cauchy estimates wᵢ² ≤ lengthᵢ Eᵢ, the maximum chord length √2 ε,
and the one-dimensional Gaussian square integral bound on total E.
Combine them with independence to obtain the stated variance constant.
Geometry of the chords and the continuum integral remain inputs. -/
theorem line_variance (w l E : ι → ℝ) {ε h : ℝ} (he : 0 ≤ ε) (hh : 0 < h)
    (hi : ∀ i ∈ s, MemLp (N i) 2 P)
    (ind : Set.Pairwise (s : Set ι) fun i j => IndepFun (N i) (N j) P)
    (var : ∀ i ∈ s, variance (N i) P = σ^2)
    (cell : ∀ i ∈ s, w i ^ 2 ≤ l i * E i)
    (chord : ∀ i ∈ s, l i ≤ sqrt 2 * ε)
    (pos : ∀ i ∈ s, 0 ≤ E i)
    (total : ∑ i ∈ s, E i ≤ 1/(2 * sqrt π * h)) :
    variance (∑ i ∈ s, fun ω => w i * N i ω) P ≤ ε / (sqrt (2*π) * h) * σ^2 := by
  rw [pixel_variance w hi ind var]
  refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
  calc
    _ ≤ ∑ i ∈ s, sqrt 2 * ε * E i := sum_le_sum fun i hi =>
      (cell i hi).trans (mul_le_mul_of_nonneg_right (chord i hi) (pos i hi))
    _ ≤ sqrt 2 * ε * (1/(2 * sqrt π * h)) := by
      rw [← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left total (by positivity)
    _ = _ := by
      rw [sqrt_mul (by norm_num : (0:ℝ) ≤ 2)]
      field_simp
      nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2),
        congrArg (fun z : ℝ => z * ε) (Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2))]

#print axioms line_variance

end NonLocalLib.Application.G1Pixels
