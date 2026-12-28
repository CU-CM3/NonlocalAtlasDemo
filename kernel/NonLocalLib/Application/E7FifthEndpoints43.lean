module

public import NonLocalLib.Application.E7FifthRepresentative43
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# E7 · Finite entropy on the two limiting slices

Caffarelli and Vázquez, arXiv:1001.0410v2 (2010), pp. 9–12.
Endpoint integrals appearing in the inequality are genuine
Lebesgue integrals, even if the limit vanishes on a large set.
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.E7Fifth
open MeasureTheory Filter Topology Set Metric Module Real
open E12Energy
open scoped NNReal ENNReal RealInnerProductSpace

namespace Entropy
open Dissipation E6Continue.Spectral E7Entropy

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] [Nontrivial E]
    {a b c d k s r T t A B C L D M η δ μ α β : ℝ}
    {x y z e : E} {u : E → ℝ} {U : ℝ → E → ℝ}

variable {H h g W : ℝ → ℝ} {v A₀ J P : E → ℝ} {G : E → E} {w : Waves E}

variable {m d B₀ : ℕ → ℝ} {Q : ℕ → E → ℝ} {F V₀ : ℕ → ℝ → E → ℝ}
    {G₁ : ℕ → ℝ → E → E} {W₁ : ℕ → ℝ → Waves E}

def FiniteSlice (u : E → ℝ) : Prop :=
  Integrable u ∧ (∀ᵐ x, 0 ≤ u x) ∧ Integrable (fun x => u x * log (u x))

theorem Edge.finite (he : Edge A a Q u) (hA : 0 < A) (ha : 0 < a)
    (hm : Tendsto m atTop (𝓝 0)) (hp : ∀ i, 0 < m i) (h₁ : ∀ i, m i ≤ 1)
    (hu : Measurable u) : FiniteSlice u := by
  have hb := ae_all_iff.mpr he.bound
  refine ⟨((exponential_int E ha).const_mul A).mono' hu.aestronglyMeasurable ?_,?_,
    (majorant_int A ha).mono' (continuous_mul_log.measurable.comp hu).aestronglyMeasurable ?_⟩
  · filter_upwards [he.limit,hb] with x hx hx'
    exact le_of_tendsto' hx.norm fun i =>
      (Real.norm_of_nonneg (hx' i).1).le.trans (hx' i).2
  · filter_upwards [he.limit,hb] with x hx hx'
    exact ge_of_tendsto' hx fun i => (hx' i).1
  · filter_upwards [he.limit,hb] with x hx hx'
    have hh : Tendsto (fun i => entropy (m i) (Q i x)) atTop (𝓝 (u x * log (u x))) := by
      have hh' := (continuous_mul_log.continuousAt.tendsto.comp (hx.add hm)).sub
        (continuous_mul_log.continuousAt.tendsto.comp hm)
      have ee (i : ℕ) : entropy (m i) (Q i x) =
          (Q i x + m i) * log (Q i x + m i) - m i * log (m i) := by
        have hi := hp i
        have hx₁ := (hx' i).1
        rw [(mobilities hi hx₁).1,show 1 + Q i x / m i = (Q i x + m i) / m i by
              field_simp; ring,
            log_div (by positivity) hi.ne']
        ring
      simp_rw [ee]
      simpa only [add_zero,zero_mul,sub_zero,Function.comp_def] using hh'
    exact le_of_tendsto' hh.norm fun i =>
      bound_at (u:=Q i) hA ha (hp i) (h₁ i) (hx' i).1 (hx' i).2

#print axioms Edge.finite

end Entropy

end NonLocalLib.Application.E7Fifth
