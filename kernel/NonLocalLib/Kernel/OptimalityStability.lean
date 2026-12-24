module

public import NonLocalLib.Kernel.Variational
public import NonLocalLib.Kernel.Optimality
public import NonLocalLib.Kernel.Convergence
import Mathlib.Analysis.Normed.Operator.BanachSteinhaus
import Mathlib.Topology.Order.LiminfLimsup
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith

/-!
# Stability of distributed source control

A symmetric state operator acts on the control and observation space. The
contraction of the two stationarity inequalities does not require a small
operator norm. Strong convergence of the state operators at fixed inputs
then implies strong convergence of both optima and states.
-/

public section

open Filter Topology NonLocalLib.Kernel.Variational
open scoped RealInnerProductSpace

namespace NonLocalLib.Kernel.Optimality

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Two fixed-input discrepancies suffice for a quantitative control and
state error estimate. No compactness of the admissible set is assumed. -/
theorem variational_error (S T : H →L[ℝ] H)
    (symS : S.IsSymmetric) (symT : T.IsSymmetric) (target : H) {μ : ℝ} (hμ : 0 < μ)
    {K : Set H} (z w : H) (hz : z ∈ K) (hw : w ∈ K)
    (first : Stationary S target μ K z) (second : Stationary T target μ K w)
    {η θ : ℝ} (state : ‖T z - S z‖ ≤ η)
    (adj : ‖T (S z - target) - S (S z - target)‖ ≤ θ) :
    ‖z - w‖ ≤ (‖T‖ * η + θ) / μ ∧
      ‖T w - S z‖ ≤ ‖T‖ * ((‖T‖ * η + θ) / μ) + η := by
  have h₁ := first w hw
  have h₂ := second z hz
  rw [← neg_sub z w, map_neg, inner_neg_right, inner_neg_right] at h₁
  have mono : ⟪T w - target, T (z - w)⟫ ≤ ⟪T z - target, T (z - w)⟫ := by
    apply sub_nonneg.mp
    rw [← inner_sub_left, sub_sub_sub_cancel_right, ← map_sub, real_inner_self_eq_norm_sq]
    exact sq_nonneg _
  have step : μ * ‖z - w‖ ^ 2 ≤ ⟪T (T z - target) - S (S z - target), z - w⟫ := by
    have swapS (x y : H) : ⟪S x, y⟫ = ⟪x, S y⟫ := symS x y
    have swapT (x y : H) : ⟪T x, y⟫ = ⟪x, T y⟫ := symT x y
    rw [← real_inner_self_eq_norm_sq, inner_sub_left, inner_sub_left, swapT, swapS]
    linarith only [mono, h₁, h₂]
  have stable := norm_le_div_of_energy _ hμ (norm_nonneg _)
    (step.trans (real_inner_le_norm _ _))
  have discrepancy : ‖T (T z - target) - S (S z - target)‖ ≤ ‖T‖ * η + θ := by
    have eq : T (T z - target) - S (S z - target) =
        T (T z - S z) + (T (S z - target) - S (S z - target)) := by
      simp only [map_sub]
      abel
    rw [eq]
    exact (norm_add_le _ _).trans
      (add_le_add ((T.le_opNorm _).trans (mul_le_mul_of_nonneg_left state (norm_nonneg _))) adj)
  have control := stable.trans (div_le_div_of_nonneg_right discrepancy hμ.le)
  refine ⟨control, ?_⟩
  rw [← sub_add_sub_cancel (T w) (T z) (S z), ← map_sub T w z]
  rw [norm_sub_rev z w] at control
  exact (norm_add_le _ _).trans
    (add_le_add ((T.le_opNorm _).trans (mul_le_mul_of_nonneg_left control (norm_nonneg _))) state)

variable {ι : Type*} {l : Filter ι} {K : Set H} {μ : ℝ}
    {S : H →L[ℝ] H} {T : ι → H →L[ℝ] H} {z target : H} {w : ι → H}

/-- For a uniformly bounded family, convergence on the optimal source and
the tracking residual of the limit problem suffices. -/
theorem source_limit_of_bound (symS : S.IsSymmetric) (symT : ∀ i, (T i).IsSymmetric)
    (hμ : 0 < μ) (hz : z ∈ K) (hw : ∀ i, w i ∈ K)
    (optimal : Stationary S target μ K z) (varying : ∀ i, Stationary (T i) target μ K (w i))
    {C : ℝ} (bound : ∀ᶠ i in l, ‖T i‖ ≤ C)
    (state : Tendsto (fun i => T i z) l (𝓝 (S z)))
    (adj : Tendsto (fun i => T i (S z - target)) l (𝓝 (S (S z - target)))) :
    Tendsto w l (𝓝 z) ∧ Tendsto (fun i => T i (w i)) l (𝓝 (S z)) := by
  have controls : Tendsto w l (𝓝 z) := by
    apply tendsto_iff_norm_sub_tendsto_zero.mpr
    have eta := tendsto_iff_norm_sub_tendsto_zero.mp state
    have theta := tendsto_iff_norm_sub_tendsto_zero.mp adj
    have small := ((eta.const_mul C).add theta).div_const μ
    rw [mul_zero, add_zero, zero_div] at small
    refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ small
    filter_upwards [bound] with i hi
    rw [norm_sub_rev]
    exact (variational_error S (T i) symS (symT i) target hμ z (w i)
      hz (hw i) optimal (varying i) le_rfl le_rfl).1.trans
      (div_le_div_of_nonneg_right
        (add_le_add (mul_le_mul_of_nonneg_right hi (norm_nonneg _)) le_rfl) hμ.le)
  exact ⟨controls, tendsto_of_varying_loads T bound state controls⟩

/-- Strong operator convergence gives convergence of both the control and
the state. Banach–Steinhaus supplies a uniform bound on each testing
sequence. No operator-norm convergence or uniform estimate is an input. -/
theorem source_limit [CompleteSpace H] [l.IsCountablyGenerated]
    (symS : S.IsSymmetric) (symT : ∀ i, (T i).IsSymmetric)
    (hμ : 0 < μ) (hz : z ∈ K) (hw : ∀ i, w i ∈ K)
    (optimal : Stationary S target μ K z) (varying : ∀ i, Stationary (T i) target μ K (w i))
    (fixed : ∀ y, Tendsto (fun i => T i y) l (𝓝 (S y))) :
    Tendsto w l (𝓝 z) ∧ Tendsto (fun i => T i (w i)) l (𝓝 (S z)) := by
  have along (σ : ℕ → ι) (hσ : Tendsto σ atTop l) :
      Tendsto (w ∘ σ) atTop (𝓝 z) ∧ Tendsto ((fun i => T i (w i)) ∘ σ) atTop (𝓝 (S z)) := by
    have point (y : H) : ∃ C, ∀ n, ‖T (σ n) y‖ ≤ C := by
      obtain ⟨C, hC⟩ := ((fixed y).comp hσ).norm.bddAbove_range
      exact ⟨C, fun n => hC ⟨n, rfl⟩⟩
    obtain ⟨C, bound⟩ := banach_steinhaus (g := fun n => T (σ n)) point
    exact source_limit_of_bound symS (fun n => symT (σ n)) hμ hz (fun n => hw (σ n))
      optimal (fun n => varying (σ n)) (Eventually.of_forall bound)
      ((fixed z).comp hσ) ((fixed _).comp hσ)
  exact ⟨tendsto_iff_seq_tendsto.mpr fun σ hσ => (along σ hσ).1,
    tendsto_iff_seq_tendsto.mpr fun σ hσ => (along σ hσ).2⟩

end NonLocalLib.Kernel.Optimality
