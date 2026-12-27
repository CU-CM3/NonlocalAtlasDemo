module

public import NonLocalLib.Application.F5ScaleClean
public import NonLocalLib.Application.F5ScaleZone
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Orienting the two phases across a translated strip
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


def Flat (E : Set X) (x e : X) (r c d : ℝ) :=
  ∀ y ∈ edge E, dist y x < r → |⟪e,y⟫-c| ≤ d

def Below (E : Set X) (x e : X) (r c d : ℝ) :=
  (∀ y ∈ Blowup.phase Eᶜ, dist y x < r → c-d ≤ ⟪e,y⟫) ∧
  (∀ y ∈ Blowup.phase E, dist y x < r → ⟪e,y⟫ ≤ c+d)

theorem Below.flip (h : Below E x e r c d) : Below Eᶜ x (-e) r (-c) d := by
  rw [Below,compl_compl]
  constructor
  · intro z hz hr
    rw [inner_neg_left]
    linarith [h.2 z hz hr]
  intro z hz hr
  rw [inner_neg_left]
  linarith [h.1 z hz hr]

theorem Below.reverse (h : Below E x (-e) r (-c) d) : Below Eᶜ x e r c d := by
  simpa using h.flip

theorem opposed (he : MeasurableSet E) (h : Flat E x e r c d)
    (hp : p ∈ Blowup.phase E) (hq : q ∈ Blowup.phase Eᶜ)
    (hp' : dist p x < r) (hq' : dist q x < r) :
    (⟪e,p⟫ < c-d → c-d ≤ ⟪e,q⟫) ∧ (c+d < ⟪e,p⟫ → ⟪e,q⟫ ≤ c+d) := by
  have hl : IsLinearMap ℝ (fun z : X => ⟪e,z⟫) := (innerSL ℝ e).toLinearMap.isLinear
  constructor
  · intro h₁
    by_contra! h₂
    have hu := (convex_ball x r).inter (convex_halfSpace_lt hl (c-d))
    obtain ⟨z,⟨hz,hz'⟩,hb⟩ := crosses he hu.isPreconnected
      ⟨p,⟨hp',h₁⟩,hp⟩ ⟨q,⟨hq',h₂⟩,hq⟩
    change ⟪e,z⟫ < c-d at hz'
    linarith [(abs_le.mp (h z hb hz)).1]
  intro h₁
  by_contra! h₂
  have hu := (convex_ball x r).inter (convex_halfSpace_gt hl (c+d))
  obtain ⟨z,⟨hz,hz'⟩,hb⟩ := crosses he hu.isPreconnected
    ⟨p,⟨hp',h₁⟩,hp⟩ ⟨q,⟨hq',h₂⟩,hq⟩
  change c+d < ⟪e,z⟫ at hz'
  linarith [(abs_le.mp (h z hb hz)).2]

theorem orient (he : MeasurableSet E) (h : Flat E x e r c d)
    (hp : p ∈ Blowup.phase E) (hq : q ∈ Blowup.phase Eᶜ)
    (hp' : dist p x < r) (hq' : dist q x < r)
    (lp : d < |⟪e,p⟫-c|) (lq : d < |⟪e,q⟫-c|) :
    Below E x e r c d ∨ Below Eᶜ x e r c d := by
  have h₀ := opposed he h hp hq hp' hq'
  rcases lt_abs.mp lp with a|a
  · right
    have hh := h₀.2 (by linarith)
    have hq₀ : ⟪e,q⟫ < c-d := by rcases lt_abs.mp lq with b|b <;> linarith
    rw [Below,compl_compl]
    exact ⟨fun y hy hy' => le_of_not_gt fun hi => hq₀.not_ge
        ((opposed he h hy hq hy' hq').1 hi),
      fun y hy hy' => (opposed he h hp hy hp' hy').2 (by linarith)⟩
  left
  have hh := h₀.1 (by linarith)
  have hq₀ : c+d < ⟪e,q⟫ := by rcases lt_abs.mp lq with b|b <;> linarith
  exact ⟨fun y hy hy' => (opposed he h hp hy hp' hy').1 (by linarith),
    fun y hy hy' => le_of_not_gt fun hi => hq₀.not_ge ((opposed he h hy hq hy' hq').2 hi)⟩

end NonLocalLib.Application.F5.FlatScale
