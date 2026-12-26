module

public import NonLocalLib.Application.F4CoverSubdivision
public import NonLocalLib.Application.F4CoverImageMeasure
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# F4, finite disjoint collections from adapted dyadic stopping
-/

@[expose] public section
noncomputable section

namespace NonLocalLib.Application.F4.ABP
open MeasureTheory Set Filter Topology Metric Module
open scoped RealInnerProductSpace ContDiff Classical
open Viscosity Weak
open NonLocalLib.Kernel.Pucci NonLocalLib.Kernel.Fractional

variable {n : ℕ}
local notation "X" => Space n
local notation "vol" => (volume : Measure (Space n))


variable {α β A B C D E M R r d L a b s σ c ε δ F : ℝ}
  {u f q H : Space n → ℝ} {x y z w p v : Space n} {Ω : Set (Space n)}

namespace Cube

variable {Q P : Cube n}

def Covered (u f : X → ℝ) (L R : ℝ) (Q : Cube n) :=
  ∃ 𝒬 : Set (Cube n), 𝒬.Finite ∧ 𝒬.PairwiseDisjoint body ∧
    (∀ P ∈ 𝒬, P.body ⊆ Q.body ∧ Eligible u f L R P) ∧
    ∀ x ∈ Q.lid, x ∈ contacts u → ∃ P ∈ 𝒬, x ∈ P.lid

theorem Eligible.covered (h : Eligible u f L R Q) : Covered u f L R Q := by
  refine ⟨{Q},finite_singleton _,?_,?_,fun _ hx _ => ⟨Q,rfl,hx⟩⟩
  · exact pairwiseDisjoint_singleton _ _
  rintro P rfl
  exact ⟨Subset.rfl,h⟩

theorem empty_cover (h : ∀ x ∈ Q.lid, x ∉ contacts u) : Covered u f L R Q := by
  refine ⟨∅,finite_empty,?_,by simp,?_⟩
  · intro P hp
    exact (notMem_empty _ hp).elim
  intro x hx hx'
  exact (h x hx hx').elim

theorem glue (h : ∀ e : Index n, Covered u f L R (Q.child e)) :
    Covered u f L R Q := by
  unfold Covered at h
  choose 𝒬 hf hd hb hc using h
  refine ⟨⋃ e, 𝒬 e,Set.finite_iUnion hf,?_,?_,?_⟩
  · intro P hP S hS hne
    obtain ⟨e,he⟩ := mem_iUnion.mp hP
    obtain ⟨g,hg⟩ := mem_iUnion.mp hS
    by_cases heq : e = g
    · subst g
      exact hd e he hg hne
    exact (Q.child_pairwise heq).mono (hb e P he).1 (hb g S hg).1
  · intro P hP
    obtain ⟨e,he⟩ := mem_iUnion.mp hP
    exact ⟨(hb e P he).1.trans (Q.child_body e),(hb e P he).2⟩
  intro x hx hx'
  obtain ⟨e,he⟩ := choose_child hx
  obtain ⟨P,hP,hPx⟩ := hc e x he hx'
  exact ⟨P,mem_iUnion.mpr ⟨e,hP⟩,hPx⟩

theorem descend (hR : 0 < R) (k m : ℕ) (hw : Q.width = radius R k/4)
    (hg : ∀ x ∈ Q.lid, x ∈ contacts u →
      ∃ j ∈ Icc k (k+m), Good u f L (radius R j) x) :
    Covered u f L R Q := by
  induction m generalizing Q k with
  | zero =>
    by_cases he : ∃ x ∈ Q.lid, x ∈ contacts u
    · obtain ⟨x,hx,hx'⟩ := he
      obtain ⟨j,⟨hj,hj'⟩,hh⟩ := hg x hx hx'
      have h : j = k := by omega
      subst j
      have hr : radius R k ≤ R := by simpa [radius] using radius_le hR (Nat.zero_le k)
      exact Eligible.covered ⟨x,hx,_,⟨radius_pos hR _,hr⟩,hw,hh⟩
    exact empty_cover (fun _ hx hx' => he ⟨_,hx,hx'⟩)
  | succ m ih =>
    by_cases he : ∃ x ∈ Q.lid, Good u f L (radius R k) x
    · obtain ⟨x,hx,hh⟩ := he
      have hr : radius R k ≤ R := by simpa [radius] using radius_le hR (Nat.zero_le k)
      exact Eligible.covered ⟨x,hx,_,⟨radius_pos hR _,hr⟩,hw,hh⟩
    refine glue fun e => ih (k+1) ?_ ?_
    · rw [child_width,hw,radius_succ]
      ring
    intro x hx hx'
    have hl := Q.child_lid e hx
    obtain ⟨j,⟨hj,hj'⟩,hh⟩ := hg x hl hx'
    have hne : j ≠ k := by
      rintro rfl
      exact he ⟨x,hl,hh⟩
    exact ⟨j,⟨by omega,by omega⟩,hh⟩

#print axioms descend

end Cube

end NonLocalLib.Application.F4.ABP
