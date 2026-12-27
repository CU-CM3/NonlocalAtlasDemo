module

public import NonLocalLib.Application.E4BoundExponents
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# E4 · Local boundedness for the Dirichlet problem
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.E4.Bound
open MeasureTheory Filter Topology Set Metric
open Real
open scoped ENNReal NNReal Classical BigOperators

variable {p s σ a b β γ δ ε l k t r R H V K M F A C D Y d m Z N q : ℝ}
variable {i j : ℕ}

open NonLocalLib.Kernel E12Energy E1InteriorSupport E6Coercivity
open Caccioppoli PowerTest E1InteriorCutoff

variable {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] {μ : Measure E} [μ.IsAddHaarMeasure]
    {S T B Ω Ω' : Set E} {u w f v φ η : E → ℝ} {o x y : E}


variable {g L : ℝ} {J : E → ℝ}

open TestSplit

variable {ρ τ : ℝ}

variable {Q : ℝ≥0∞}

-- claim: E4-t3-2@1
/-- Theorem 3.2 (2018 CVGMT manuscript, p.16). On Euclidean space with
Lebesgue measure the constant depends on N, s, p, q and the inner radius
ratio alone. The result even allows any exterior values for which the
solution belongs to the space in Definition 2.10. Only inclusion of the
outer ball is needed. Here τ is the radius ratio and s*p the order in
the kernel. The reciprocal of infinity is interpreted as zero. -/
theorem local_bound [Nontrivial E] (μ : Measure E) [μ.IsAddHaarMeasure]
    (hp : 1 < p) (hs : 0 < s) (hs' : s < 1)
    (hq : Allowed (dim E) (s*p) Q) (hτ : 0 < τ) (hτ' : τ < 1) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (Ω Ω' : Set E) (f u : E → ℝ) (o : E) (R : ℝ),
      Dirichlet μ Ω Ω' p (dim E+s*p) f u → MemLp f Q (μ.restrict Ω) →
      0 < R → ball o R ⊆ Ω →
      eLpNorm u ∞ (μ.restrict (ball o (τ*R))) ≤ ENNReal.ofReal (C *
        (average μ p u o R + tailSize μ p (s*p) u o (τ*R) +
         (R^(s*p-dim E*reciprocal Q) * (eLpNorm f Q (μ.restrict (ball o R))).toReal)^((p-1)⁻¹))) := by
  have hp' := zero_lt_one.trans hp
  have hσ := mul_pos hs hp'
  have hσ' := mul_lt_of_lt_one_left hp' hs'
  obtain ⟨hq',hg⟩ := hq.bounds dim_pos hσ
  obtain ⟨Z,hZ,D,hD',hD,hsc⟩ := select_constants (τ := τ) μ hp hσ hg
  obtain ⟨C,hC,hc⟩ := choose_multiplier hp' D Z (dim E)
  refine ⟨C,hC,?_⟩
  intro Ω Ω' f u o R hu hf hR hi
  let _ := finite_ball μ o R
  have hf' := source_of_lp hq' (hf.mono_measure (Measure.restrict_mono hi le_rfl))
  exact ess_bound hp hσ hσ' (reciprocal_le hq') hg hD hD' hZ hsc hR hτ hτ' hi hu hf' hC hc

#print axioms local_bound

end NonLocalLib.Application.E4.Bound
