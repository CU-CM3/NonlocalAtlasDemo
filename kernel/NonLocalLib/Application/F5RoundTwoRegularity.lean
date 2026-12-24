module

public import NonLocalLib.Application.F5
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.Topology.MetricSpace.HausdorffDimension
public import Mathlib.Analysis.Calculus.FDeriv.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

open MeasureTheory Filter Topology Set
open scoped RealInnerProductSpace ContDiff NNReal ENNReal

noncomputable section

namespace NonLocalLib.Application.F5

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

-- claim: F5-t6-1@1
/-- Theorem 6.1, differentiability at a graph point from dyadic flatness.
If the affine slopes converge in operator norm and the normalized height
error is bounded by C q^k with q < 1, identify the derivative at the base
point. Graph representation, the slope convergence and Hölder control
of the tangent field have to be established geometrically. -/
theorem differentiableFromSlabs {f : X → ℝ} {x : X}
    {A : ℕ → X →L[ℝ] ℝ} {T : X →L[ℝ] ℝ} {q C : ℝ}
    (hq : q ∈ Ico (0 : ℝ) 1) (hA : Tendsto A atTop (𝓝 T))
    (h : ∀ k z, ‖z‖ ≤ (1/2 : ℝ)^k →
      ‖f (x+z) - f x - A k z‖ ≤ (C * q^k) * (1/2 : ℝ)^k) :
    HasFDerivAt f T x := by
  rw [hasFDerivAt_iff_isLittleO_nhds_zero]
  apply Asymptotics.IsLittleO.of_bound
  intro ε hε
  have hq' : Tendsto (fun k : ℕ => C*q^k) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hq.1 hq.2).const_mul C
  obtain ⟨N,hN⟩ := eventually_atTop.mp
    ((hq'.eventually (gt_mem_nhds (by positivity : 0 < ε/4))).and
      (hA.eventually (Metric.ball_mem_nhds _ (half_pos hε))))
  have hhalf : (0 : ℝ) < 1/2 := by norm_num
  filter_upwards [Metric.ball_mem_nhds (0 : X) (pow_pos hhalf N)] with z hz
  rw [Metric.mem_ball, dist_zero_right] at hz
  by_cases hzero : z = 0
  · simp [hzero]
  obtain ⟨k, h₁, h₂⟩ := exists_nat_pow_near_of_lt_one (norm_pos_iff.mpr hzero)
    (hz.le.trans (pow_le_one₀ hhalf.le (by norm_num))) hhalf (by norm_num)
  have hk : N ≤ k := by
    by_contra! hlt
    exact h₁.not_ge (hz.le.trans (pow_le_pow_of_le_one hhalf.le (by norm_num) hlt))
  obtain ⟨hsmall, hnear⟩ := hN k hk
  rw [dist_eq_norm] at hnear
  rw [pow_succ] at h₁
  calc
    _ = ‖(f (x+z) - f x - A k z) + (A k - T) z‖ := by
      rw [show (A k - T) z = A k z - T z from rfl]; ring_nf
    _ ≤ _ := (norm_add_le _ _).trans (add_le_add (h k z h₂) ((A k - T).le_opNorm z))
    _ ≤ ε * ‖z‖ := by
      linarith only [mul_le_mul_of_nonneg_right hsmall.le (pow_nonneg hhalf.le k),
        mul_le_mul_of_nonneg_left h₁.le hε.le,
        mul_le_mul_of_nonneg_right hnear.le (norm_nonneg z)]

#print axioms differentiableFromSlabs

-- claim: F5-t2-4@1
/-- Theorem 2.4, construction of the exceptional set. The good points
lie in a union of regular neighborhoods. If the residual points are
covered by countably many pieces of finite (n−2)-measure, their set is
closed and has dimension at most n−2. The measure estimates and regular
charts themselves remain inputs. -/
theorem exceptionalSet {Y : Type*} [MetricSpace Y] [MeasurableSpace Y] [BorelSpace Y]
    {S : Set Y} (hs : IsClosed S) {ι : Type*} (U : ι → Set Y) (hu : ∀ i, IsOpen (U i))
    (n : ℕ) (F : ℕ → Set Y) (hc : S \ (⋃ i, U i) ⊆ ⋃ j, F j)
    (hf : ∀ j, μH[((n - 2 : ℕ) : ℝ)] (F j) ≠ ⊤) :
    ∃ B ⊆ S, IsClosed B ∧ dimH B ≤ ((n - 2 : ℕ) : ℝ≥0∞) ∧
      ∀ x ∈ S \ B, ∃ i, x ∈ U i := by
  refine ⟨S \ (⋃ i, U i), sdiff_subset, hs.sdiff (isOpen_iUnion hu), ?_, ?_⟩
  · refine (dimH_mono hc).trans ?_
    rw [dimH_iUnion]
    apply iSup_le
    intro j
    simpa only [ENNReal.coe_natCast] using dimH_le_of_hausdorffMeasure_ne_top (s := F j)
      (d := ((n - 2 : ℕ) : ℝ≥0)) (by simpa only [NNReal.coe_natCast] using hf j)
  · intro x hx
    apply mem_iUnion.mp
    by_contra h
    exact hx.2 ⟨hx.1,h⟩

#print axioms exceptionalSet

-- claim: F5-t10-1@1
/-- Theorem 10.1, forward energy comparison on a product cylinder.
Given the a.e. slice comparisons for the extension energy, use Fubini
and the nonnegative vertical component to deduce the cylinder comparison.
The extension characterization, admissibility of the sliced tests and
the reverse cutoff construction are outside this implication. -/
theorem productComparison {Y : Type*} [MeasurableSpace Y] (μ : Measure Y) [SFinite μ]
    (I : Set ℝ) [IsFiniteMeasure (volume.restrict I)]
    (w : Y → ℝ) (u : Y → ℝ) (v b : ℝ → Y → ℝ)
    (hw : ∀ᵐ y ∂μ, 0 ≤ w y)
    (hu : Integrable (fun y => w y * u y ^ 2) μ)
    (hv : Integrable (fun p : ℝ × Y => w p.2 * v p.1 p.2 ^ 2) ((volume.restrict I).prod μ))
    (hvb : Integrable (fun p : ℝ × Y => w p.2 * (v p.1 p.2 ^ 2 + b p.1 p.2 ^ 2))
      ((volume.restrict I).prod μ))
    (hs : ∀ᵐ t ∂volume.restrict I, (∫ y, w y * u y ^ 2 ∂μ) ≤
      ∫ y, w y * v t y ^ 2 ∂μ) :
    (∫ p : ℝ × Y, w p.2 * u p.2 ^ 2 ∂((volume.restrict I).prod μ)) ≤
      ∫ p : ℝ × Y, w p.2 * (v p.1 p.2 ^ 2 + b p.1 p.2 ^ 2) ∂((volume.restrict I).prod μ) := by
  have h₀ : Integrable (fun p : ℝ × Y => w p.2 * u p.2 ^ 2) ((volume.restrict I).prod μ) :=
    hu.comp_snd (volume.restrict I)
  refine le_trans ?_ (integral_mono_ae hv hvb ?_)
  · rw [integral_prod _ h₀, integral_prod _ hv]
    exact integral_mono_ae h₀.integral_prod_left hv.integral_prod_left hs
  · filter_upwards [Measure.quasiMeasurePreserving_snd.ae hw] with p hp
    exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (sq_nonneg _)) hp

#print axioms productComparison

end NonLocalLib.Application.F5
