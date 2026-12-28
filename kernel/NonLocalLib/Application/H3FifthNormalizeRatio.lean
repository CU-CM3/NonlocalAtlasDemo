module

public import NonLocalLib.Application.H3FifthBoundedLinear

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# H3 · Two convergent single-time laws control the real normalization
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.H3Fifth

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ENNReal
variable {Ω W I : Type*} [MeasurableSpace Ω] [MeasurableSpace W]
    {P : Measure Ω} {Q : Measure W} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    {β c t s r x u v δ ε : ℝ}
open Function
namespace LimitWalk
open Spatial Renewal Payoff
variable {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E]
    [SecondCountableTopology E] [NormedSpace ℝ E]
    {B : ℝ → E ≃L[ℝ] E} {Y : ℕ → Ω → E} {K : ℝ → E →L[ℝ] E}
    {V : W → E} {A : W → ℝ → E} {η : ℝ≥0∞} {q : ℝ → ℝ}

-- claim: H3-t4-2@1
/-- Journal pp. 625 and 631. Passing between B(r) and B(floor r)
needs only one-time convergence, fullness of the limit and compactness
of the unit sphere of matrices. An unbounded subsequence would produce
a nonzero norm-one linear map sending the full limit to zero in law. -/
theorem bounded_adjustment [SecondCountableTopology (E →L[ℝ] E)]
    [ProperSpace (E →L[ℝ] E)]
    (law : TendstoInDistribution (atOne B Y) atTop V (fun _ => P) Q)
    (hf : Full Q V) : Comparison B := by
  by_contra hn
  obtain ⟨r,hr,hp,hr'⟩ := unbounded_sequence hn
  let c (n : ℕ) := ‖adjustment B (r n)‖⁻¹
  let L (n : ℕ) := c n • adjustment B (r n)
  have hc : Tendsto c atTop (𝓝 0) := tendsto_inv_atTop_zero.comp hr'
  have hL (n : ℕ) : L n ∈ Metric.sphere (0 : E →L[ℝ] E) 1 := by
    rw [Metric.mem_sphere,dist_zero_right]
    dsimp only [L,c]
    rw [norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr (hp n).le),
      inv_mul_cancel₀ (hp n).ne']
  obtain ⟨T,hT,σ,hσ,hσ'⟩ := (isCompact_sphere _ _).tendsto_subseq hL
  have hi := hr.comp hσ.tendsto_atTop
  have h₁ := moving_operator (subsequence (integer_law law)
    (tendsto_nat_floor_atTop.comp hi)) hσ'
  have h₂ := shrinking_scalar (subsequence law hi) (hc.comp hσ.tendsto_atTop)
  have he : (fun n ω => (L ∘ σ) n
      (normalized (integer B) Y ((Nat.floor ∘ (r ∘ σ)) n) ω)) =
      (fun n ω => (c ∘ σ) n • atOne B Y ((r ∘ σ) n) ω) := by
    funext n ω
    exact congrArg (fun x => c (σ n) • x)
      (adjustment_action B (r (σ n)) (walk Y ⌊r (σ n)⌋₊ ω))
  rw [he] at h₁
  have hz := hf T (tendstoInDistribution_unique _ h₁ h₂)
  rw [Metric.mem_sphere,dist_zero_right,hz,norm_zero] at hT
  exact zero_ne_one hT

#print axioms bounded_adjustment

end LimitWalk

end NonLocalLib.Application.H3Fifth
