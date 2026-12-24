module

public import NonLocalLib.Application.G1Pixels
public import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# G1 · The continuum factor for pixel noise

Buades, Coll and Morel (2005), pp. 495–496. Work in coordinates scaled
by the Gaussian bandwidth. The normalized pixel side is r = ε/h.
The observed finite windows eventually cover each fixed point of the
scaled plane, as for an interior pixel with h tending to zero.
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.G1PixelLimit
open MeasureTheory ProbabilityTheory Real Finset Filter Topology
open scoped ENNReal ProbabilityTheory

abbrev Plane := ℝ × ℝ

def g (z : Plane) := (1 / (4*π)) * (exp (-(1/4)*z.1^2) * exp (-(1/4)*z.2^2))

theorem g_int : Integrable g := by
  have e := integrable_exp_neg_mul_sq (by norm_num : (0:ℝ) < 1/4)
  exact (e.mul_prod e).const_mul _

theorem g_bound (z : Plane) : ‖g z‖ ≤ 1/(4*π) := by
  unfold g
  rw [Real.norm_eq_abs, abs_of_pos (by positivity)]
  apply mul_le_of_le_one_right (by positivity)
  have e (t : ℝ) : exp (-(1/4)*t^2) ≤ 1 :=
    exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (by norm_num) (sq_nonneg _))
  simpa only [one_mul] using mul_le_mul (e z.1) (e z.2) (exp_pos _).le zero_le_one

theorem g_square : (∫ z : Plane, (g z)^2) = 1/(8*π) := by
  let v := fun t : ℝ => exp (-(1/2)*t^2)
  have ev (t : ℝ) : exp (-(1/4)*t^2)^2 = v t := by
    rw [sq, ← exp_add]
    unfold v
    congr 1
    ring
  have val : (∫ t : ℝ, v t) = √(π / (1/2)) := integral_gaussian _
  have alg : (fun z : Plane => (g z)^2) =
      fun z : Plane => (1 / (4*π))^2 * (v z.1 * v z.2) := by
    funext z
    simp only [g, mul_pow, ev]
  rw [alg, integral_const_mul, Measure.volume_eq_prod, integral_prod_mul v v,
    val, ← sq, Real.sq_sqrt (by positivity)]
  field_simp
  ring

def pixel (a : Plane) (r : ℝ) :=
  Set.Ico a.1 (a.1+r) ×ˢ Set.Ico a.2 (a.2+r)

theorem meas (a : Plane) (r : ℝ) : MeasurableSet (pixel a r) :=
  measurableSet_Ico.prod measurableSet_Ico

theorem finite (a : Plane) (r : ℝ) : volume (pixel a r) < ∞ := by
  rw [pixel, Measure.volume_eq_prod, Measure.prod_prod, volume_Ico, volume_Ico]
  finiteness

theorem area (a : Plane) {r : ℝ} (hr : 0 < r) : volume.real (pixel a r) = r^2 := by
  rw [pixel, Measure.volume_eq_prod, measureReal_prod_prod, volume_real_Ico, volume_real_Ico]
  simp [max_eq_left hr.le, sq]

theorem close {r : ℝ} {a z y : Plane} (hz : z ∈ pixel a r) (hy : y ∈ pixel a r) :
    dist y z ≤ r := by
  obtain ⟨⟨z₁,z₂⟩,⟨z₃,z₄⟩⟩ := hz
  obtain ⟨⟨y₁,y₂⟩,⟨y₃,y₄⟩⟩ := hy
  rw [Prod.dist_eq, max_le_iff, Real.dist_eq, Real.dist_eq, abs_le, abs_le]
  exact ⟨⟨by linarith,by linarith⟩,⟨by linarith,by linarith⟩⟩

def weight (a : Plane) (r : ℝ) := ∫ z in pixel a r, g z

theorem weight_bound (a : Plane) {r : ℝ} (hr : 0 < r) :
    ‖weight a r / r^2‖ ≤ 1/(4*π) := by
  have h := norm_setIntegral_le_of_norm_le_const (finite a r) (fun z _ => g_bound z)
  rw [area a hr] at h
  rwa [norm_div, Real.norm_of_nonneg (sq_nonneg _), div_le_iff₀ (sq_pos_of_pos hr)]

theorem weight_close (z : Plane) (ε : ℝ) (he : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ r : ℝ, 0 < r → r < δ → ∀ a : Plane, z ∈ pixel a r →
      |weight a r / r^2 - g z| ≤ ε := by
  have cont : Continuous g := by unfold g; fun_prop
  obtain ⟨δ,d0,bound⟩ := Metric.continuousAt_iff.mp (cont.continuousAt (x := z)) ε he
  refine ⟨δ,d0,fun r hr rd a hz => ?_⟩
  have osc (y : Plane) (hy : y ∈ pixel a r) : ‖g y - g z‖ ≤ ε := by
    rw [← dist_eq_norm]
    exact (bound ((close hz hy).trans_lt rd)).le
  have ine := norm_setIntegral_le_of_norm_le_const (f := fun y => g y - g z)
    (finite a r) osc
  rw [integral_sub g_int.integrableOn (integrableOn_const (finite a r).ne),
    setIntegral_const, area a hr, smul_eq_mul, Real.norm_eq_abs] at ine
  rw [div_sub' (sq_pos_of_pos hr).ne', abs_div, abs_of_nonneg (sq_nonneg r),
    div_le_iff₀ (sq_pos_of_pos hr)]
  exact ine

variable {ι : Type*}

def projected (S : Finset ι) (a : ι → Plane) (r : ℝ) (z : Plane) :=
  ∑ i ∈ S, (pixel (a i) r).indicator (fun y => (weight (a i) r/r^2) * g y) z

theorem projected_int (S : Finset ι) (a : ι → Plane) (r : ℝ) :
    Integrable (projected S a r) :=
  integrable_finsetSum S fun i _ => (g_int.const_mul _).indicator (meas (a i) r)

theorem projected_sum (S : Finset ι) (a : ι → Plane) (r : ℝ) :
    (∫ z, projected S a r z) = (∑ i ∈ S, weight (a i) r ^ 2) / r^2 := by
  unfold projected
  rw [integral_finsetSum S (fun i _ =>
    (g_int.const_mul (weight (a i) r / r^2)).indicator (meas (a i) r)), Finset.sum_div]
  apply sum_congr rfl
  intro i _
  rw [integral_indicator (meas _ _), integral_const_mul]
  unfold weight
  ring

theorem projected_at {S : Finset ι} {a : ι → Plane} {r : ℝ}
    (disj : Set.Pairwise (↑S : Set ι) fun i j => Disjoint (pixel (a i) r) (pixel (a j) r))
    {i : ι} (hi : i ∈ S) {z : Plane} (hz : z ∈ pixel (a i) r) :
    projected S a r z = weight (a i) r / r^2 * g z := by
  unfold projected
  rw [sum_eq_single_of_mem i hi, Set.indicator_of_mem hz]
  intro j hj ne
  exact Set.indicator_of_notMem (Set.disjoint_left.mp (disj hi hj ne.symm) hz) _

theorem quadrature (S : ℕ → Finset ι) (a : ℕ → ι → Plane)
    {r : ℕ → ℝ} (hr : ∀ n, 0 < r n) (small : Tendsto r atTop (𝓝 0))
    (disj : ∀ n, Set.Pairwise (↑(S n) : Set ι)
      fun i j => Disjoint (pixel (a n i) (r n)) (pixel (a n j) (r n)))
    (cover : ∀ z, ∀ᶠ n in atTop, ∃ i ∈ S n, z ∈ pixel (a n i) (r n)) :
    Tendsto (fun n => (∑ i ∈ S n, weight (a n i) (r n) ^ 2) / (r n)^2)
      atTop (𝓝 (1/(8*π))) := by
  let P := fun n => projected (S n) (a n) (r n)
  have domination (n : ℕ) (z : Plane) : ‖P n z‖ ≤ 1/(4*π) * ‖g z‖ := by
    by_cases h : ∃ i ∈ S n, z ∈ pixel (a n i) (r n)
    · obtain ⟨i,hi,hz⟩ := h
      unfold P
      rw [projected_at (disj n) hi hz, norm_mul]
      exact mul_le_mul_of_nonneg_right (weight_bound _ (hr _)) (norm_nonneg _)
    · have zero : P n z = 0 := sum_eq_zero fun i hi =>
        Set.indicator_of_notMem (fun hz => h ⟨i,hi,hz⟩) _
      rw [zero, norm_zero]
      positivity
  have point (z : Plane) : Tendsto (fun n => P n z) atTop (𝓝 (g z ^ 2)) := by
    refine Metric.tendsto_nhds.mpr fun ε e0 => ?_
    obtain ⟨δ,d0,bd⟩ := weight_close z (ε/(|g z|+1)) (by positivity)
    filter_upwards [cover z,small.eventually (gt_mem_nhds d0)] with n hn hδ
    obtain ⟨i,hi,hz⟩ := hn
    unfold P
    rw [projected_at (disj n) hi hz, Real.dist_eq, sq (g z), ← sub_mul, abs_mul]
    refine lt_of_le_of_lt (mul_le_mul_of_nonneg_right (bd (r n) (hr n) hδ _ hz)
      (abs_nonneg _)) ?_
    rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity : 0 < |g z|+1)]
    linarith
  have H : Tendsto (fun n => ∫ z, P n z) atTop (𝓝 (∫ z, (g z)^2)) :=
    tendsto_integral_of_dominated_convergence (fun z => 1/(4*π) * ‖g z‖)
      (fun n => (projected_int _ _ _).aestronglyMeasurable) (g_int.norm.const_mul _)
      (fun n => Eventually.of_forall (domination n)) (Eventually.of_forall point)
  simpa only [P, projected_sum, g_square] using H

-- claim: G1-t2-2@2
/-- Theorem 2.2 at an interior pixel. In units of the bandwidth, each
square pixel has side r = ε/h and weight equal to the Gaussian integral
over the square. For r tending to zero, with the scaled windows exhausting
the plane, variance divided by r² tends to σ²/(8π). Independence at each
fixed resolution suffices. The common noise variance can also be zero. -/
theorem pixel_noise {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (S : ℕ → Finset ι) (a : ℕ → ι → Plane)
    {r : ℕ → ℝ} (hr : ∀ n, 0 < r n) (small : Tendsto r atTop (𝓝 0))
    (disj : ∀ n, Set.Pairwise (↑(S n) : Set ι)
      fun i j => Disjoint (pixel (a n i) (r n)) (pixel (a n j) (r n)))
    (cover : ∀ z, ∀ᶠ n in atTop, ∃ i ∈ S n, z ∈ pixel (a n i) (r n))
    (N : ℕ → ι → Ω → ℝ) (σ : ℝ)
    (hi : ∀ n, ∀ i ∈ S n, MemLp (N n i) 2 P)
    (ind : ∀ n, Set.Pairwise (↑(S n) : Set ι) fun i j => IndepFun (N n i) (N n j) P)
    (var : ∀ n, ∀ i ∈ S n, Var[N n i;P] = σ^2) :
    Tendsto (fun n =>
      Var[∑ i ∈ S n, fun ω => weight (a n i) (r n) * N n i ω;P] / (r n)^2)
      atTop (𝓝 (σ^2/(8*π))) := by
  have H := (quadrature S a hr small disj cover).mul_const (σ^2)
  rw [show 1/(8*π) * σ^2 = σ^2/(8*π) by ring] at H
  apply H.congr
  intro n
  rw [G1Pixels.pixel_variance (fun i => weight (a n i) (r n)) (hi n) (ind n) (var n),
    div_mul_eq_mul_div]

#print axioms pixel_noise

end NonLocalLib.Application.G1PixelLimit
