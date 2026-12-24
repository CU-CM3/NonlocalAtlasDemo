module

public import NonLocalLib.Application.C7Shift
public import NonLocalLib.Application.C7Truncation
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# C7 · Coercivity from controlled cancellation

The uniform lower bound on truncated row forms in the revised
statement is used to control the negative parts in L¹.
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.C7Cancellation
open MeasureTheory Set Filter Topology NonLocalLib.Application.C7Graph NonLocalLib.Application.C7Comparison
open NonLocalLib.Application.C7Forms NonLocalLib.Application.C7Truncation NonLocalLib.Application.C7Shift
open NonLocalLib.Kernel.Variational
open scoped RealInnerProductSpace ENNReal

variable {E V : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    [MeasurableSpace V] [BorelSpace V] {d : Data E V} {C D P : ℝ}

theorem skew_nonneg (h : Comparison d C D) (hc : Cancellation d) (u : d.space) :
    0 ≤ ⟪line h u,projection h (d.state u)⟫ := by
  obtain ⟨M,hM,hb⟩ := hc.lower
  let q (n : ℕ) (x : E) := row d n x (d.state u x)
  let neg (n : ℕ) (x : E) := max (-q n x) 0
  have hi (n : ℕ) : Integrable (q n) := (integrable_row h hc u n).integral_prod_left
  have hq (n : ℕ) : Integrable (neg n) := (hi n).neg_part
  have hz (x : E) (hx : d.state u x = 0) (n : ℕ) : q n x = 0 := by
    simp [q,row,point,hx]
  have lim : ∀ᵐ x ∂volume, Tendsto (fun n => neg n x) atTop (𝓝 0) := by
    filter_upwards [hc.limit, d.outside u] with x hx ho
    by_cases hΩ : x ∈ d.Ω
    · refine tendsto_order.2 ⟨fun ε hε => Eventually.of_forall (fun n =>
        hε.trans_le (le_max_right _ _)), ?_⟩
      intro ε hε
      filter_upwards [hx hΩ (d.state u x) ε hε] with n hn
      exact max_lt (neg_lt.mpr hn) hε
    simp [neg,hz x (ho hΩ)]
  have dom (n : ℕ) : ∀ᵐ x ∂volume, ‖neg n x‖ ≤ M * ‖d.state u x‖^2 := by
    filter_upwards [hb,d.outside u] with x hx ho
    rw [Real.norm_eq_abs, abs_of_nonneg (le_max_right _ _)]
    by_cases hΩ : x ∈ d.Ω
    · exact max_le (neg_le.mpr (hx hΩ _ n)) (by positivity)
    simp [neg,hz x (ho hΩ),ho hΩ]
  have hB := ((memLp_two_iff_integrable_sq_norm
    (Lp.memLp (d.state u)).aestronglyMeasurable).mp (Lp.memLp _)).const_mul M
  have small : Tendsto (fun n => ∫ x, neg n x) atTop (𝓝 0) := by
    simpa only [integral_zero] using tendsto_integral_of_dominated_convergence
      (f := fun _ => (0:ℝ)) _ (fun n => (hq n).aestronglyMeasurable) hB dom lim
  have hle (n : ℕ) : -(∫ x, q n x) ≤ ∫ x, neg n x := by
    rw [← integral_neg]
    exact integral_mono (hi n).neg (hq n) (fun _ => le_max_left _ _)
  exact neg_nonpos.mp (le_of_tendsto_of_tendsto' (limit_integral h hc u).neg small hle)

theorem coercive (h : Comparison d C D) (hc : Cancellation d) (hP : 0 ≤ P)
    (pk : ∀ u : d.space, ‖d.state u‖^2 ≤ P * ‖d.field u‖^2) (u : d.space) :
    (2*(P+1))⁻¹ * ‖u‖^2 ≤ form h u u := by
  rw [form_apply,real_inner_self_eq_norm_sq,inv_mul_le_iff₀ (by positivity)]
  have h0 := skew_nonneg h hc u
  nlinarith only [pk u,d.norm_eq u,h0,mul_nonneg hP h0]

-- claim: C7-result-2@2
/-- Theorem 2.5, revised cancellation condition. Under the additional
uniform lower bound on truncated row quadratic forms, all dual loads
have exactly one solution with zero exterior values. -/
theorem zero_exterior (Ω : Set E) (k a t : E × E → ℝ)
    (hk : ∀ z, 0 ≤ k z) (h : Comparison (system Ω k a t) C D)
    (hc : Cancellation (system Ω k a t)) (hP : 0 ≤ P)
    (pk : ∀ u : (system Ω k a t).space,
      ‖(system Ω k a t).state u‖^2 ≤ P * ‖(system Ω k a t).field u‖^2)
    (f : StrongDual ℝ (system Ω k a t).space) :
    ∃! u, ∀ v, weak (system Ω k a t) u v = f v := by
  have he (u v : (system Ω k a t).space) :
      weak (system Ω k a t) u v = form h u v := (variational h hk u v).symm
  simp_rw [he]
  exact NonLocalLib.Kernel.Variational.existsUnique (form h)
    ⟨(2*(P+1))⁻¹, by positivity,
      fun u => by rw [mul_assoc, ← sq]; exact coercive h hc hP pk u⟩ f

#print axioms zero_exterior

end NonLocalLib.Application.C7Cancellation
