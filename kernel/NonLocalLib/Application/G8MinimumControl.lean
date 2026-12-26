module

public import NonLocalLib.Application.G8MinimumComparison
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Bounds away from the labels and choice of constants
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.G8.Balls.Variational
open MeasureTheory Set Metric Filter Topology Module
open scoped ENNReal

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  {μ : Measure E} {z : E} {r : ℝ}
  {Ω U W : Set E} {u : E → ℝ} {G : E → E →L[ℝ] ℝ}


open scoped ContDiff
variable {γ : E → ℝ} {a b s L R : ℝ} {ι : Type*} {p : ι → E}


omit [MeasurableSpace E] [BorelSpace E] in
theorem outer_bound (hb : Bornology.IsBounded Ω)
    (hc : ContinuousOn γ (closure Ω \ range p)) (hr : 0 < r) :
    ∃ M : ℝ, ∀ x ∈ Ω, (∀ i, r ≤ dist x (p i)) → γ x ≤ M := by
  let S := ⋂ i, {x | r ≤ dist x (p i)}
  have hS : IsClosed S := isClosed_iInter fun i =>
    isClosed_le continuous_const (continuous_id.dist continuous_const)
  have hsub : closure Ω ∩ S ⊆ closure Ω \ range p := by
    rintro x ⟨hx,h⟩
    refine ⟨hx,?_⟩
    rintro ⟨i,rfl⟩
    have ht : r ≤ dist (p i) (p i) := mem_iInter.mp h i
    simp [hr.not_ge] at ht
  obtain ⟨M,hM⟩ := (hb.isCompact_closure.inter_right hS).exists_bound_of_continuousOn
    (hc.mono hsub)
  exact ⟨M,fun x hx ht => (le_abs_self (γ x)).trans (hM x ⟨subset_closure hx,mem_iInter.mpr ht⟩)⟩

structure Bounds (B : Profile E) (γ : E → ℝ) (p : ι → E) (Ω : Set E) (a b r M : ℝ) : Prop where
  large : 1 ≤ M
  scale : B.cost a b * (r^(a+2))⁻¹ ≤ M
  regular : ∀ x ∈ Ω, (∀ i, r/2 ≤ dist x (p i)) → γ x ≤ M

omit [MeasurableSpace E] [BorelSpace E] in
theorem have_bounds (B : Profile E) (a b : ℝ) (hb : Bornology.IsBounded Ω)
    (hc : ContinuousOn γ (closure Ω \ range p)) (hr : 0 < r) :
    ∃ M : ℝ, Bounds B γ p Ω a b r M := by
  obtain ⟨K,hK⟩ := outer_bound hb hc (half_pos hr)
  exact ⟨max 1 (max (B.cost a b * (r^(a+2))⁻¹) K),le_max_left _ _,
    (le_max_left _ _).trans (le_max_right _ _),fun x hx h =>
      (hK x hx h).trans ((le_max_right _ _).trans (le_max_right _ _))⟩

end NonLocalLib.Application.G8.Balls.Variational
