module

public import NonLocalLib.Application.H3FifthObservation
public import NonLocalLib.Application.H3FifthForwardCounts
public import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# H3 · Linear maps along a sequence of spatial weak laws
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

/-- In particular a full law in the sense of the paper has no
nonzero continuous linear image supported at the origin. -/
def Full (Q : Measure W) (V : W → E) :=
  ∀ T : E →L[ℝ] E, Q.map (fun w => T (V w)) = Q.map (fun _ => (0:E)) → T = 0

theorem moving_operator [SecondCountableTopology (E →L[ℝ] E)]
    {X : ℕ → Ω → E} {T : ℕ → E →L[ℝ] E} {S : E →L[ℝ] E}
    (h : TendstoInDistribution X atTop V (fun _ => P) Q) (ht : Tendsto T atTop (𝓝 S)) :
    TendstoInDistribution (fun n ω => T n (X n ω)) atTop (fun w => S (V w))
      (fun _ => P) Q := by
  let _ := borel (E →L[ℝ] E)
  have : BorelSpace (E →L[ℝ] E) := ⟨rfl⟩
  have h₁ : TendstoInMeasure P (fun n _ => T n) atTop (fun _ => S) :=
    tendstoInMeasure_of_tendsto_ae (fun _ => aestronglyMeasurable_const)
      (Eventually.of_forall fun _ => ht)
  exact h.continuous_comp_prodMk_of_tendstoInMeasure_const
    (g := fun x : E × (E →L[ℝ] E) => x.2 x.1) (by fun_prop)
    h₁ (fun _ => aemeasurable_const)

theorem shrinking_scalar {X : ℕ → Ω → E} {q : ℕ → ℝ}
    (h : TendstoInDistribution X atTop V (fun _ => P) Q) (ht : Tendsto q atTop (𝓝 0)) :
    TendstoInDistribution (fun n ω => q n • X n ω) atTop (fun _ : W => (0:E))
      (fun _ => P) Q := by
  have h₁ : TendstoInMeasure P (fun n _ => q n) atTop (fun _ => 0) :=
    tendstoInMeasure_of_tendsto_ae (fun _ => aestronglyMeasurable_const)
      (Eventually.of_forall fun _ => ht)
  have hh := h.continuous_comp_prodMk_of_tendstoInMeasure_const
    (g := fun x : E × ℝ => x.2 • x.1) (by fun_prop)
    h₁ (fun _ => aemeasurable_const)
  simpa only [zero_smul] using hh

omit [NormedSpace ℝ E] [SecondCountableTopology E] in
theorem subsequence {ι ι' : Type*} {l : Filter ι} {l' : Filter ι'}
    {X : ι → Ω → E} {u : ι' → ι}
    (h : TendstoInDistribution X l V (fun _ => P) Q) (hu : Tendsto u l' l) :
    TendstoInDistribution (fun n => X (u n)) l' V (fun _ => P) Q :=
  ⟨fun n => h.forall_aemeasurable (u n),h.aemeasurable_limit,h.tendsto.comp hu⟩

#print axioms moving_operator

end LimitWalk

end NonLocalLib.Application.H3Fifth
