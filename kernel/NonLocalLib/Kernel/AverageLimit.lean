module

public import NonLocalLib.Kernel.BoundedAverage
import Mathlib.Tactic.Positivity

/-!
# Weak inputs and compact averages

Finite-dimensional pointwise tests and domination on the finite
observation set prove compactness of the mixed pairing. Only one of
the two bounded sequences has to tend weakly to zero.
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Kernel.BoundedAverage

open MeasureTheory Set Filter Topology
open scoped RealInnerProductSpace ENNReal
open NonLocalLib.Kernel.JumpSpace

variable {X E : Type*} [MeasurableSpace X] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {μ : Measure X} [IsFiniteMeasure μ]
    {K : X × X → E → E} {B M : ℝ}

variable {u v : ℕ → Lp E 2 μ}

def WeakZero (u : ℕ → Lp E 2 μ) :=
  ∀ y : Lp E 2 μ, Tendsto (fun n => ⟪u n,y⟫) atTop (𝓝 0)

theorem Rows.square_limit (hk : Rows K B) (hw : WeakZero u) (x : X) :
    Tendsto (fun n => ‖average μ K (u n) x‖ ^ 2) atTop (𝓝 0) := by
  let b := stdOrthonormalBasis ℝ E
  have ht (i : Fin (Module.finrank ℝ E)) :
      Tendsto (fun n => ⟪b i,average μ K (u n) x⟫ ^ 2) atTop (𝓝 0) := by
    obtain ⟨w,he⟩ := hk.test (μ:=μ) x (b i)
    simp_rw [he]
    simpa using (hw w).pow 2
  have hc := tendsto_finsetSum Finset.univ (fun i _ => ht i)
  simpa only [b.sum_sq_inner_right,Finset.sum_const_zero] using hc

theorem Rows.average_limit (hk : Rows K B) (hu : ∀ n, ‖u n‖ ≤ M)
    (hw : WeakZero u) :
    Tendsto (fun n => ‖(hk.avg_mem (u n)).toLp _‖) atTop (𝓝 0) := by
  let F (n : ℕ) (x : X) := ‖average μ K (u n) x‖ ^ 2
  have hf (n : ℕ) : Integrable (F n) μ :=
    (memLp_two_iff_integrable_sq_norm (hk.avg_mem (u n)).aestronglyMeasurable).mp (hk.avg_mem _)
  have hd : Tendsto (fun n => ∫ x, F n x ∂μ) atTop (𝓝 (∫ _ : X, (0:ℝ) ∂μ)) := by
    apply tendsto_integral_of_dominated_convergence (fun _ => (B * (M^2+μ.real univ))^2)
      (fun n => (hf n).1) (integrable_const _)
    · intro n
      filter_upwards with x
      unfold F
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      exact pow_le_pow_left₀ (norm_nonneg _) (hk.average_bound (hu n) _) _
    exact ae_of_all _ (hk.square_limit hw)
  have he (n : ℕ) : (∫ x, F n x ∂μ) = ‖(hk.avg_mem (u n)).toLp _‖ ^ 2 := by
    rw [← integral_norm_sq]
    apply integral_congr_ae
    filter_upwards [(hk.avg_mem (u n)).coeFn_toLp] with x hx
    simp only [F,hx]
  simp only [he,integral_zero] at hd
  simpa only [Real.sqrt_sq (norm_nonneg _),Real.sqrt_zero] using hd.sqrt

theorem Rows.mixed_limit (hk : Rows K B) (hu : ∀ n, ‖u n‖ ≤ M)
    (hw : WeakZero u) {N : ℝ} (hv : ∀ n, ‖v n‖ ≤ N) :
    Tendsto (fun n => ∫ p, mixed K (v n) (u n) p ∂μ.prod μ) atTop (𝓝 0) := by
  have he := (hk.average_limit hu hw).const_mul N
  rw [mul_zero] at he
  apply squeeze_zero_norm _ he
  intro n
  rw [hk.pairing,Real.norm_eq_abs]
  exact (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right (hv n) (norm_nonneg _))

#print axioms Rows.mixed_limit

end NonLocalLib.Kernel.BoundedAverage
