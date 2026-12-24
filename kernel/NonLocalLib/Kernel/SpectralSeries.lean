module

public import NonLocalLib.Kernel.Spectral
public import Mathlib.Analysis.InnerProductSpace.Subspace
public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Positivity

/-!
# Orthogonal synthesis on an increasing set of modes

A square summable envelope for the amplified data controls every
finite projection. Completeness gives convergence in the target space.
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Kernel.Spectral
open Filter Topology

variable {ι E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {v : ι → E} {B : ℝ} {f : ι → ℂ} {m F : ι → ℝ}

def series (w : ι → E) (a : ι → ℂ) (p : ι → ℝ) : E :=
  ∑' i, ((p i : ℂ) * a i) • w i

/-- Bound every finite synthesis by a common square-sum estimate. -/
theorem envelope (hv : Orthonormal ℂ v) (s : Finset ι) (hB : 0 ≤ B)
    (h : ∀ i, |m i| * ‖f i‖ ≤ B * F i) (hs : Summable fun i => F i ^ 2) :
    ‖apply s v f m‖ ≤ B * Real.sqrt (∑' i, F i ^ 2) := by
  have hp : 0 ≤ ∑' i, F i ^ 2 := tsum_nonneg fun _ => sq_nonneg _
  apply le_of_sq_le_sq _ (by positivity)
  rw [apply, norm_sq hv, mul_pow, Real.sq_sqrt hp]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left
    (hs.sum_le_tsum s (fun _ _ => sq_nonneg _)) (sq_nonneg B))
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, ← mul_pow]
  exact pow_le_pow_left₀ (by positivity) (h i) 2

variable [CompleteSpace E]

/-- No completeness of the orthogonal family is assumed. The conclusion
is convergence to synthesis, in the ambient Hilbert norm. -/
theorem converge (hv : Orthonormal ℂ v)
    (h : ∀ i, |m i| * ‖f i‖ ≤ B * F i) (hs : Summable fun i => F i ^ 2) :
    Tendsto (fun s : Finset ι => apply s v f m) atTop (𝓝 (series v f m)) := by
  have hq : Summable (fun i => ‖(m i : ℂ) * f i‖ ^ 2) := by
    apply Summable.of_nonneg_of_le (fun i => sq_nonneg _) _ (hs.mul_left (B^2))
    intro i
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, ← mul_pow]
    exact pow_le_pow_left₀ (by positivity) (h i) 2
  have hc := (hv.orthogonalFamily.summable_iff_norm_sq_summable
    (fun i => (m i : ℂ) * f i)).mpr hq
  simp only [LinearIsometry.toSpanSingleton_apply] at hc
  exact hc.hasSum

theorem series_bound (hv : Orthonormal ℂ v) (hB : 0 ≤ B)
    (h : ∀ i, |m i| * ‖f i‖ ≤ B * F i) (hs : Summable fun i => F i ^ 2) :
    ‖series v f m‖ ≤ B * Real.sqrt (∑' i, F i ^ 2) :=
  le_of_tendsto (converge hv h hs).norm (Eventually.of_forall fun s => envelope hv s hB h hs)

end NonLocalLib.Kernel.Spectral
