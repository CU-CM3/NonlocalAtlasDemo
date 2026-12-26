module

public import NonLocalLib.Application.F5SlabMonotone
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Module

/-!
# F5, constancy of phase in a cap disjoint from the interface
-/

@[expose] public section
noncomputable section

namespace NonLocalLib.Application.F5.ClassicalArea
open MeasureTheory Set Filter Topology Metric Module
open scoped RealInnerProductSpace ContDiff Classical

variable {n : ℕ}
local notation "X" => Space n
local notation "vol" => (volume : Measure (Space n))


variable {E F Ω : Set (Space n)} {x y z e v h p : Space n}
  {U V W : Space n → Space n} {f g q : Space n → ℝ}
  {A B C D L P M R r s t a c d ε δ η : ℝ}
  {b : OrthonormalBasis (Fin n) ℝ (Space n)}

def Flat (E : Set X) (x e : X) (r δ : ℝ) :=
  ∀ y ∈ closedBall x r, y ∈ frontier E → |height x e y| ≤ δ*r

def TopFree (E : Set X) (x e : X) (r δ : ℝ) :=
  ∀ y ∈ closedBall x r, δ*r < height x e y → y ∉ E

def LowFull (E : Set X) (x e : X) (r δ : ℝ) :=
  ∀ y ∈ closedBall x r, height x e y < -(δ*r) → y ∈ E

theorem Flat.compl (h : Flat E x e r δ) : Flat Eᶜ x e r δ := by
  intro y hy hz
  rw [frontier_compl] at hz
  exact h _ hy hz

theorem Flat.neg (h : Flat E x e r δ) : Flat E x (-e) r δ := by
  intro y hy hz
  simpa [height] using h _ hy hz

theorem top_choice (h : Flat E x e r δ) :
    TopFree E x e r δ ∨ TopFree Eᶜ x e r δ := by
  let S := closedBall x r ∩ {y | δ*r < height x e y}
  have hc : Convex ℝ S := by
    apply (convex_closedBall _ _).inter
    intro y hy z hz s t hs ht hst
    change δ*r < height x e y at hy
    change δ*r < height x e z at hz
    change δ*r < height x e (s • y + t • z)
    rw [height,inner_sub_right,inner_add_right,real_inner_smul_right,real_inner_smul_right]
    rw [height,inner_sub_right] at hy hz
    rcases lt_or_eq_of_le hs with hs'|hs'
    · linarith [mul_lt_mul_of_pos_left hy hs',mul_le_mul_of_nonneg_left hz.le ht,
        congrArg (fun a => a*(δ*r+⟪e,x⟫)) hst]
    linarith [mul_lt_mul_of_pos_left hz (by linarith : 0 < t),mul_le_mul_of_nonneg_left hy.le hs,
      congrArg (fun a => a*(δ*r+⟪e,x⟫)) hst]
  have hno (y : X) (hy : y ∈ S) : y ∉ frontier E :=
    fun hz => not_lt.mpr ((le_abs_self _).trans (h _ hy.1 hz)) hy.2
  have h₁ (y : X) (hy : y ∈ S) (he : y ∈ E) : y ∈ interior E :=
    Classical.byContradiction fun hh => hno y hy ⟨subset_closure he,hh⟩
  have h₂ (y : X) (hy : y ∈ S) (he : y ∉ E) : y ∈ interior Eᶜ :=
    Classical.byContradiction fun hh => hno y hy (by
      rw [← frontier_compl]
      exact ⟨subset_closure he,hh⟩)
  have hu : S ⊆ interior E ∪ interior Eᶜ := fun z hz =>
    (em (z ∈ E)).elim (fun he => Or.inl (h₁ _ hz he)) (fun he => Or.inr (h₂ _ hz he))
  by_contra! hh
  unfold TopFree at hh
  push Not at hh
  obtain ⟨⟨u,hu',hu₁,hu₂⟩,v,hv,hv₁,hv₂⟩ := hh
  have hs : u ∈ S := ⟨hu',hu₁⟩
  have ht : v ∈ S := ⟨hv,hv₁⟩
  obtain ⟨y,_,h₃,h₄⟩ := hc.isPreconnected (interior E) (interior Eᶜ)
    isOpen_interior isOpen_interior hu ⟨u,hs,h₁ u hs hu₂⟩ ⟨v,ht,h₂ v ht hv₂⟩
  exact (show y ∉ E from interior_subset h₄) (interior_subset h₃)

#print axioms top_choice

end NonLocalLib.Application.F5.ClassicalArea
