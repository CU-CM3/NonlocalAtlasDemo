module

public import NonLocalLib.Application.H3JumpControl
public import NonLocalLib.Kernel.JumpLimit
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# H3 · Resolving a cell with an arbitrary counting clock

Each jump index has a real threshold. Several indices may have the
same threshold. A single large jump can be placed exactly there even
when some of the intermediate indices are skipped.
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.H3.Jump

open MeasureTheory Set Filter Topology
open scoped RealInnerProductSpace ENNReal
open NonLocalLib.Kernel NonLocalLib.Application.H3Fifth
open ProbabilityTheory Spatial LimitWalk Stopping
open Skorokhod

variable {Ω W E : Type*} [MeasurableSpace Ω] [MeasurableSpace W]
    {P : Measure Ω} {Q : Measure W} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
    [SecondCountableTopology E] {Y : ℕ → Ω → E} {B : ℝ → E ≃L[ℝ] E}
    {A : W → ℝ → E} {a δ ε η r T : ℝ} {k m n : ℕ} {F : E ≃L[ℝ] E}

variable {N : ℝ → ℕ} {u : ℕ → ℝ} {s t h : ℝ}

def Schedule (N : ℝ → ℕ) :=
  ∀ i : ℕ, ∃ b : ℝ, ∀ t ≥ 0, i ≤ N t ↔ b ≤ t

theorem Schedule.mono (h : Schedule N) (hs : 0 ≤ s) (ht : s ≤ t) : N s ≤ N t := by
  obtain ⟨b,hb⟩ := h (N s)
  exact (hb _ (hs.trans ht)).mpr (((hb s hs).mp le_rfl).trans ht)

def track (Y : ℕ → Ω → E) (F : E ≃L[ℝ] E) (N : ℝ → ℕ) (ω : Ω) (t : ℝ) :=
  F (walk Y (N t) ω)

omit [MeasurableSpace Ω] [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E] in
theorem track_dist {i j : ℕ} (hij : i ≤ j) (Y : ℕ → Ω → E) (F : E ≃L[ℝ] E) (ω : Ω) :
    dist (F (walk Y j ω)) (F (walk Y i ω)) =
      ‖F (walk (shift Y i) (j-i) ω)‖ := by
  rw [dist_eq_norm,← map_sub,walk_diff hij]
  rfl

omit [MeasurableSpace Ω] [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E] in
theorem split_cell (p : Schedule N) (hs : 0 ≤ s) (ht : s < t) (he : 0 < ε)
    {ω : Ω} (ho : ω ∉ twice (shift Y (N s)) F ε (N t-N s)) :
    Split (track Y F N ω) (2*ε) s t := by
  let k := N s
  let m := N t-k
  let Z := shift Y k
  let i := hit Z F ε m ω
  let x := track Y F N ω
  have hk := p.mono hs ht.le
  have hx (v) (hv : v ∈ Icc s t) : k ≤ N v ∧ N v-k ≤ m := by
    exact ⟨p.mono hs hv.1,Nat.sub_le_sub_right (p.mono (hs.trans hv.1) hv.2) k⟩
  have d (v) (hv : v ∈ Icc s t) : dist (x v) (x s) = ‖F (walk Z (N v-k) ω)‖ :=
    track_dist (hx _ hv).1 Y F ω
  by_cases h : ω ∈ escape Z F ε m
  · obtain ⟨j,hj,hf⟩ := h
    have hi : ε < ‖F (walk Z i ω)‖ := hit_event hj hf
    have hi' : 0 < i := Nat.pos_of_ne_zero fun h₀ => by
      rw [h₀] at hi
      simp [walk,(not_lt.mpr he.le)] at hi
    have hi'' : i ≤ m := hit_le _ _ _ _ _
    obtain ⟨b,hb⟩ := p (k+i)
    have hsb : s < b := lt_of_not_ge fun h' => (Nat.lt_add_of_pos_right hi').not_ge
      ((hb s hs).mpr h')
    have hbt : b ≤ t := (hb t (hs.trans ht.le)).mp (by unfold m at hi''; unfold k at *; omega)
    refine ⟨b,⟨hsb,hbt⟩,?_,?_⟩
    · intro v hv
      have hv' : v ∈ Icc s t := ⟨hv.1,hv.2.le.trans hbt⟩
      have hlo : ¬ k+i ≤ N v := fun e => hv.2.not_ge ((hb v (hs.trans hv.1)).mp e)
      apply le_trans _ (show ε ≤ 2*ε by linarith)
      rw [show dist (track Y F N ω v) (track Y F N ω s) = _ from d _ hv']
      apply le_of_not_gt
      intro h'
      have hs' : i ≤ N v-k := Nat.sInf_le (s := test Z F ε m ω) (Or.inr h')
      have := (hx v hv').1
      omega
    have hh : ω ∉ escape (shift Z i) F ε m := by
      intro hh'
      exact ho (mem_iUnion.mpr ⟨⟨i,Nat.lt_succ_of_le hi''⟩,⟨rfl,hi⟩,hh'⟩)
    have ha (v) (hv : v ∈ Icc b t) : dist (x v) (F (walk Y (k+i) ω)) ≤ ε := by
      have h₁ := (hb v ((hs.trans hsb.le).trans hv.1)).mpr hv.1
      have h₂ := p.mono ((hs.trans hsb.le).trans hv.1) hv.2
      unfold x track
      rw [track_dist h₁]
      have heq : shift Z i = shift Y (k+i) := by
        funext j
        simp only [Z,shift,add_assoc]
      rw [← heq]
      exact le_of_not_gt fun h' => hh ⟨_,by unfold m; omega,h'⟩
    intro v hv
    refine (dist_triangle_right (x v) (x t) (F (walk Y (k+i) ω))).trans ?_
    exact (add_le_add (ha v hv) (ha t ⟨hbt,le_rfl⟩)).trans_eq (two_mul _).symm
  refine ⟨t,⟨ht,le_rfl⟩,?_,?_⟩
  · intro v hv
    have h' : v ∈ Icc s t := ⟨hv.1,hv.2.le⟩
    refine (d v h').trans_le (le_trans (le_of_not_gt ?_) (show ε ≤ 2*ε by linarith))
    exact fun e => h ⟨_,(hx v h').2,e⟩
  intro v hv
  rw [le_antisymm hv.2 hv.1,dist_self]
  positivity

#print axioms split_cell

end NonLocalLib.Application.H3.Jump
