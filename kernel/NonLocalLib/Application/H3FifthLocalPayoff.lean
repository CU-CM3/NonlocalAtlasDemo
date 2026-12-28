module

public import NonLocalLib.Application.H3FifthOscillation

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# H3 · Uniform approximation of conditional tests on compact sets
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
namespace Payoff
variable {D : Type*} [NormedAddCommGroup D] [MeasurableSpace D] [BorelSpace D]
    [SecondCountableTopology D] [ProperSpace D]
    {F : ℕ → D → ℝ} {f : D → ℝ} {C : ℝ}

def EvenTail (F : ℕ → D → ℝ) : Prop :=
  ∀ ε > 0, ∃ δ > 0, ∀ᶠ n in atTop,
    ∀ x y, dist x y < δ → dist (F n x) (F n y) ≤ ε

def PointLimit (F : ℕ → D → ℝ) (f : D → ℝ) : Prop :=
  ∀ x, Tendsto (fun n => F n x) atTop (𝓝 (f x))

omit [MeasurableSpace D] [BorelSpace D] [SecondCountableTopology D] [ProperSpace D] in
theorem EvenTail.limit (h : EvenTail F) (hp : PointLimit F f) (he : 0 < ε) :
    ∃ δ > 0, (∀ᶠ n in atTop, ∀ x y, dist x y < δ → dist (F n x) (F n y) ≤ ε) ∧
      ∀ x y, dist x y < δ → dist (f x) (f y) ≤ ε := by
  obtain ⟨δ,hδ,hm⟩ := h ε he
  refine ⟨δ,hδ,hm,fun x y hxy => ?_⟩
  exact le_of_tendsto ((hp x).dist (hp y)) (hm.mono fun _ hn => hn _ _ hxy)

omit [MeasurableSpace D] [BorelSpace D] [SecondCountableTopology D] [ProperSpace D] in
theorem EvenTail.continuous (h : EvenTail F) (hp : PointLimit F f) :
    Continuous f := by
  apply Metric.continuous_iff.mpr
  intro x ε he
  obtain ⟨δ,hδ,_,hh⟩ := h.limit hp (half_pos he)
  exact ⟨δ,hδ,fun _ hy => (hh _ _ hy).trans_lt (half_lt_self he)⟩

omit [MeasurableSpace D] [BorelSpace D] [SecondCountableTopology D] [ProperSpace D] in
theorem EvenTail.compact (h : EvenTail F) (hp : PointLimit F f) {s : Set D}
    (hs : IsCompact s) (he : 0 < ε) :
    ∀ᶠ n in atTop, ∀ x ∈ s, dist (F n x) (f x) ≤ ε := by
  obtain ⟨δ,hδ,hm,hh⟩ := h.limit hp (show 0 < ε/3 by positivity)
  obtain ⟨K,_,hK,hcov⟩ := hs.finite_cover_balls hδ
  have hk : ∀ᶠ n in atTop, ∀ y ∈ K, dist (F n y) (f y) < ε/3 :=
    (eventually_all_finite hK).mpr fun y _ => (Metric.tendsto_nhds.mp (hp y)) _ (by positivity)
  filter_upwards [hm,hk] with n hn ha
  intro x hx
  obtain ⟨y,hy,hd⟩ := mem_iUnion₂.mp (hcov hx)
  have hxy : dist x y < δ := hd
  have h₁ := hn x y hxy
  have h₂ := hh x y hxy
  rw [dist_comm (f x)] at h₂
  linarith [dist_triangle (F n x) (F n y) (f x),dist_triangle (F n y) (f y) (f x),ha y hy]

#print axioms EvenTail.compact

end Payoff

end NonLocalLib.Application.H3Fifth
