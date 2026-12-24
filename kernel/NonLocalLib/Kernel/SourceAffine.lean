module

public import NonLocalLib.Kernel.SourceInterpolation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# A local affine interpolation criterion

The weights are differences of nodal coordinates between the endpoints
of a subsegment of a cell. They reproduce constants and affine increments.
Local radii may vary. A common bound on the variation of the weights,
after multiplication by the local radius, yields a global Lipschitz
error bound by telescoping along straight segments.
-/

@[expose] public section

noncomputable section

open MeasureTheory Set Filter Topology
open scoped Classical ContDiff

namespace NonLocalLib.Kernel.SourceForm

open BondScale Isotropic BondGraph Directional

section Affine

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {v u : E → ℝ} {H M K : ℝ} {x y : E}

/-- Either the error vanishes at both endpoints, or a single affine
stencil describes the change in the interpolant. The latter uses
differences of weights, so that they sum to zero. -/
def Step (v u : E → ℝ) (H K : ℝ) (x y : E) : Prop :=
  (u x = v x ∧ u y = v y) ∨
    ∃ (R : ℝ) (m : ℕ) (z : Fin m → E) (d : Fin m → ℝ),
      ‖y - x‖ ≤ R ∧ R ≤ H ∧ (∀ i, ‖z i - x‖ ≤ R) ∧
      (∑ i, d i) = 0 ∧ (∑ i, d i • (z i - x)) = y - x ∧
      u y - u x = ∑ i, d i * v (z i) ∧
      (∑ i, |d i|) * R ≤ K * ‖y - x‖

def PiecewiseAffine (v u : E → ℝ) (H K : ℝ) : Prop :=
  ∀ x y : E, ∃ (m : ℕ) (z : ℕ → E), z 0 = x ∧ z m = y ∧
    (∑ i ∈ Finset.range m, ‖z (i + 1) - z i‖) = ‖y - x‖ ∧
    ∀ i < m, Step v u H K (z i) (z (i + 1))

def error (v : E → ℝ) (x y : E) := v y - v x - fderiv ℝ v x (y - x)

theorem error_bound (b : Horizon.Bounds v M) (small : ‖y - x‖ ≤ 1) :
    |error v x y| ≤ M * ‖y - x‖ ^ 2 := by
  have r := remainder b.smooth b.third x (y - x)
  rw [add_sub_cancel] at r
  have q := (quad_bound v x (y - x)).trans
    (mul_le_mul_of_nonneg_right (b.second x) (sq_nonneg _))
  have cubic : ‖y - x‖ ^ 3 ≤ ‖y - x‖ ^ 2 := by
    rw [pow_succ]
    exact mul_le_of_le_one_right (sq_nonneg _) small
  have r' := r.trans (mul_le_mul_of_nonneg_left cubic (div_nonneg b.nonneg zero_le_two))
  rcases abs_le.mp r' with ⟨l, u⟩
  rcases abs_le.mp q with ⟨a, c⟩
  unfold error
  exact abs_le.mpr ⟨by linarith only [l, a], by linarith only [u, c]⟩

theorem Step.bound (a : Step v u H K x y) (b : Horizon.Bounds v M)
    (pos : 0 ≤ K) (small : H ≤ 1) (size : 0 ≤ H) :
    |(v y - u y) - (v x - u x)| ≤ (M * (1 + K) * H) * ‖y - x‖ := by
  have mp := b.nonneg
  rcases a with ⟨e, f⟩ | ⟨R, m, z, d, dist, big, vertices, zero, affine, interp, shape⟩
  · rw [e, f, sub_self, sub_self, sub_zero, abs_zero]
    positivity
  have rp := (norm_nonneg _).trans dist
  have eq : (v y - u y) - (v x - u x) = error v x y - ∑ i, d i * error v x (z i) := by
    have der := congrArg (fderiv ℝ v x) affine
    simp only [map_sum, map_smul, smul_eq_mul] at der
    simp only [error, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, zero, zero_mul,
      der, ← interp]
    ring
  have avg : |∑ i, d i * error v x (z i)| ≤ (∑ i, |d i|) * (M * R ^ 2) := by
    apply (Finset.abs_sum_le_sum_abs _ _).trans
    rw [Finset.sum_mul]
    apply Finset.sum_le_sum
    intro i _
    rw [abs_mul]
    apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
    exact (error_bound b ((vertices i).trans (big.trans small))).trans
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (vertices i) 2) mp)
  have local₀ := (error_bound b (dist.trans (big.trans small))).trans
    (mul_le_mul_of_nonneg_left
      (show ‖y - x‖ ^ 2 ≤ H * ‖y - x‖ by
        rw [sq]; exact mul_le_mul_of_nonneg_right (dist.trans big) (norm_nonneg _)) mp)
  have local₁ : (∑ i, |d i|) * (M * R ^ 2) ≤ M * (K * ‖y - x‖) * H := by
    calc
      _ = M * ((∑ i, |d i|) * R) * R := by ring
      _ ≤ _ := mul_le_mul (mul_le_mul_of_nonneg_left shape mp) big rp (by positivity)
  rw [eq]
  exact (abs_sub _ _).trans ((add_le_add local₀ (avg.trans local₁)).trans_eq (by ring))

theorem PiecewiseAffine.bound (a : PiecewiseAffine v u H K) (b : Horizon.Bounds v M)
    (pos : 0 ≤ K) (small : H ≤ 1) (size : 0 ≤ H) (x y : E) :
    |(v y - u y) - (v x - u x)| ≤ M * (1 + K) * H * ‖y - x‖ := by
  obtain ⟨m, z, hx, hy, total, step⟩ := a x y
  have eq := Finset.sum_range_sub (fun i => v (z i) - u (z i)) m
  rw [hx, hy] at eq
  rw [← eq, ← total, Finset.mul_sum]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  exact Finset.sum_le_sum fun i hi => (step i (Finset.mem_range.mp hi)).bound b pos small size

end Affine

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {Ω : Set E} {u : E → ℝ} {k : ℝ → ℝ} {δ a c : ℝ} {r : ℕ → ℝ} {finite : volume Ω ≠ ⊤}

/-- Trial membership is automatic for a measurable zero extension
representing a vector in a conforming subspace. -/
theorem trial_of_represents (s : MeasurableSet Ω) (p : Profile E k) (h : 0 < δ)
    {W : Submodule ℝ (space univ Ω False finite k δ)} (meas : Measurable u)
    (out : ∀ x ∉ Ω, u x = 0) (mem : Represents W u) : Trial Ω k δ u := by
  obtain ⟨x, eq⟩ := mem
  have sq : Square u := ⟨meas, (memLp_two_iff_integrable_sq meas.aestronglyMeasurable).mp
    ((Lp.memLp (observe _ x.val)).ae_eq eq)⟩
  refine ⟨sq, out, density_integrable s p h sq ?_⟩
  apply (finite_iff_gradient MeasurableSet.univ p h sq).mpr
  exact (Lp.memLp (field _ x.val)).ae_eq (field_eq x.val eq)

/-- The smaller spaces supply exact nodal increments and a uniform
bound on the variation of their affine weights on each segment. -/
def AffineFamily (W : ∀ n, Submodule ℝ (space univ Ω False finite k (r n)))
    (H : ℕ → ℝ) : Prop :=
  ∀ v : E → ℝ, ContDiff ℝ ∞ v → HasCompactSupport v → tsupport v ⊆ Ω →
    ∃ (u : ℕ → E → ℝ) (K : ℝ), 0 ≤ K ∧ ∀ n,
      Measurable (u n) ∧ (∀ x ∉ Ω, u n x = 0) ∧ Represents (W n) (u n) ∧
      PiecewiseAffine v (u n) (H n) K

theorem affine_approximation (core : Core k a c) (s : MeasurableSet Ω)
    (p : Profile E k) (h : ∀ n, 0 < r n)
    (V W : ∀ n, Submodule ℝ (space univ Ω False finite k (r n)))
    (includeV : ∀ n, V n ≤ W n) (H : ℕ → ℝ)
    (size : ∀ n, H n ∈ Icc (0 : ℝ) 1) (lim : Tendsto H atTop (𝓝 0))
    (mesh : AffineFamily V H) : Approximates W := by
  intro v smooth compact inside
  obtain ⟨u, K, pos, step⟩ := mesh v smooth compact inside
  obtain ⟨M, b⟩ := Horizon.bounds smooth compact
  have tr (n : ℕ) : Trial Ω k (r n) (u n) :=
    trial_of_represents s p (h n) (step n).1 (step n).2.1 (step n).2.2.1
  refine ⟨u, tr, fun n => ?_, ?_⟩
  · obtain ⟨x, eq⟩ := (step n).2.2.1
    exact ⟨⟨x.val, includeV n x.property⟩, eq⟩
  · apply tendsto_zero_iff_norm_tendsto_zero.mpr
    simp_rw [Real.norm_eq_abs]
    apply squeeze_zero (fun _ => abs_nonneg _) (fun n =>
      volume_error core s finite p (h n)
        ((square_of_compact smooth.continuous compact).sub (tr n).square)
        ((step n).2.2.2.bound b pos (size n).2 (size n).1))
    simpa only [mul_zero, zero_pow (by decide : 2 ≠ 0), zero_mul] using
      (((lim.const_mul (M * (1 + K))).pow 2).const_mul (volume.real Ω)).mul_const
        (Module.finrank ℝ E : ℝ)

end NonLocalLib.Kernel.SourceForm
