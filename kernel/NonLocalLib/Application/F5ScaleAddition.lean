module

public import NonLocalLib.Application.F5ContinuePropagation
public import NonLocalLib.Application.F5ContinueCurvature
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Additions to a minimizing phase and the complementary phase
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.F5.FlatScale
open MeasureTheory Filter Topology Set Metric
open NonLocalLib.Application.F5Density Blowup Curvature
open scoped ENNReal NNReal RealInnerProductSpace Pointwise Classical

variable {n : ℕ} {s α r R a b c d t l ρ δ : ℝ} {E Ω F : Set (Space n)}
    {e x y p q : Space n} {i j k m : ℕ}
local notation "X" => Space n
local notation "vol" => (volume : Measure (Space n))
local notation "π₂" => Measure.prod vol vol


theorem reversed (s : ℝ) (Ω E : Set X) :
    perimeter s Ω Eᶜ = perimeter s Ω E := by
  unfold perimeter
  rw [← lintegral_prod_swap (pairs s Ω E)]
  refine lintegral_congr fun z => ?_
  simp [pairs, indicator, and_left_comm, or_comm, norm_sub_rev z.2 z.1]

theorem other (hm : Minimal s Ω E) : Minimal s Ω Eᶜ := by
  refine ⟨by rw [reversed]; exact hm.1, ?_⟩
  intro G hg
  change perimeter s Ω Eᶜ ≤ perimeter s Ω G
  rw [reversed, ← reversed s Ω G]
  exact hm.2 ⟨hg.1.compl, fun x hx => by simp [hg.2 x hx]⟩

theorem super (ho : MeasurableSet Ω) (he : MeasurableSet E)
    (hm : Minimal s Ω E) : Supersolution s Ω E := by
  intro A ha hsub
  have hG : E ∪ A ∈ admissible Ω E := by
    refine ⟨he.union ha, fun x hx => ?_⟩
    exact ⟨fun h => h.resolve_right (fun j => hx (hsub j).2), Or.inl⟩
  have swap : interaction s A E = interaction s E A := by
    unfold interaction
    rw [← lintegral_prod_swap (directed s E A)]
    refine lintegral_congr fun z => ?_
    simp [directed, indicator, and_comm, norm_sub_rev z.2 z.1]
  rw [swap]
  apply ENNReal.le_of_add_le_add_left hm.1
  refine (add_le_add (hm.2 hG) le_rfl).trans ?_
  unfold perimeter interaction
  rw [← lintegral_add_left (pairMeasurable s ho hG.1),
    ← lintegral_add_left (pairMeasurable s ho he)]
  refine lintegral_mono fun z => ?_
  by_cases hx : z.1 ∈ A
  · have h : z.1 ∉ E := (hsub hx).1
    simp [pairs,directed,indicator,hx,h,(hsub hx).2]
  by_cases hy : z.2 ∈ A
  · have h : z.2 ∉ E := (hsub hy).1
    simp [pairs,directed,indicator,hx,hy,h,(hsub hy).2]
  simp [pairs,directed,indicator,hx,hy]

theorem edge_other (E : Set X) : edge Eᶜ = edge E := by
  ext x
  simp only [edge,mem_ofPred_eq,Boundary,compl_compl,and_comm]

end NonLocalLib.Application.F5.FlatScale
