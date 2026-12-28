module

public import NonLocalLib.Application.H3FifthRatios

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# H3 · A compact-uniform theorem for regularly varying spatial matrices
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.H3Fifth

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ENNReal
variable {Ω W I : Type*} [MeasurableSpace Ω] [MeasurableSpace W]
    {P : Measure Ω} {Q : Measure W} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    {β c t s r x u v δ ε : ℝ}
namespace Variation
open Spatial
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {B : ℝ → E ≃L[ℝ] E} {K : ℝ → E →L[ℝ] E} {n m L : ℕ} {C d a : ℝ}

-- claim: H3-t4-1@1
/-- Journal pp. 625, 630–631. Derive uniform control on integer
matrix ratios from pointwise regular variation along each fixed ray.
For measurable norming matrices, the two factors in the ratio can
simultaneously avoid a single exceptional set of small Lebesgue measure.
No commutation of the matrices is required. -/
theorem Pointwise.regular [SecondCountableTopology (E →L[ℝ] E)]
    (h : Pointwise B K) : Regular (fun n => B n) K := by
  refine ⟨h.decay,h.continuous,?_⟩
  intro L hL ε he
  have hl : (1:ℝ) ≤ L := by exact_mod_cast (by omega : 1 ≤ L)
  obtain ⟨D,hD⟩ := (isCompact_Icc (a := (1:ℝ)) (b := L)).exists_bound_of_continuousOn
    (h.continuous.mono Icc_subset_Ici_self)
  have hd := (norm_nonneg _).trans (hD 1 ⟨le_rfl,hl⟩)
  have hp : 0 < D+1 := by positivity
  let a := min (1/4) (ε/8/(D+1))
  have ha : 0 < a := by unfold a; positivity
  have h₁ : a*(D+1) ≤ ε/8 := (le_div_iff₀ hp).mp (min_le_right _ _)
  filter_upwards [h.transfer hl ha (min_le_left _ _) hD] with m hm
  intro n hn hn'
  exact (hm n hn (by exact_mod_cast hn')).trans_lt (by linarith)

namespace Pointwise
#print axioms regular
end Pointwise

end Variation

end NonLocalLib.Application.H3Fifth
