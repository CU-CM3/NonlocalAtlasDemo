module

public import NonLocalLib.Application.E8BoundaryCritical
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Boundary correction of arbitrarily small cost
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.E8.Boundary
open MeasureTheory Filter Topology Set Metric
open Real
open scoped ENNReal NNReal Classical BigOperators

open scoped RealInnerProductSpace ContDiff
open C10 (Space)
open NonLocalLib.Kernel

variable {n : ℕ} {s a d r R B t δ ε K L : ℝ} {k m : ℕ}
local notation "X" => Space n

variable {u f g : Space n → ℝ} {x y v c h : Space n} {Ω S : Set (Space n)}

theorem boundary_layers [NeZero n] (hs : 0 < s) (hl : s ≤ 1/2) (hc : IsCompact S)
    (hn : S.Nonempty) (ht : Thin S K) (hu : Whole s u) (hb : ∀ x, |u x| ≤ B) :
    Layers s S u (fun k => u * cut S (width k)) (2*energy s u + 2*B^2*(4*K*budget n s)) := by
  have ha (k : ℕ) := cut_uniform hs hl ht hc.isBounded hn (widths k).1 (widths k).2
  have hw (k : ℕ) := bounded_product hu hb (ha k).1 (cut_abs (widths k).1 hn)
  refine ⟨fun i => (hw i).1,?_,?_,layers_fade hc hn ht u⟩
  · intro i
    exact (hw i).2.trans (by gcongr;exact (ha i).2)
  · intro i
    refine ⟨width i,(widths i).1,fun x hx => ?_⟩
    rw [Pi.mul_apply,cut_one (widths i).1 hn hx,mul_one]

theorem correction [NeZero n] (hs : 0 < s) (hl : s ≤ 1/2) (hc : IsCompact S)
    (hn : S.Nonempty) (hg : LocalGraphs S) (hu : Whole s u) (hb : ∀ x, |u x| ≤ B)
    (he : 0 < ε) : ∃ f, Whole s f ∧ Matches S u f ∧ energy s f < ε := by
  obtain ⟨K,ht⟩ := hg.thin hc
  exact (boundary_layers hs hl hc hn ht hu hb).small he

theorem jump_sub (s : ℝ) (u f : X → ℝ) :
    jump s (u-f) = jump s u - jump s f := by
  funext z
  simp only [jump,Pi.sub_apply]
  ring

theorem Whole.sub (hu : Whole s u) (hf : Whole s f) : Whole s (u-f) :=
  ⟨hu.meas.sub hf.meas,hu.field.sub hf.field,by rw [jump_sub];exact hu.diff.sub hf.diff⟩

theorem remove_boundary [NeZero n] (hs : 0 < s) (hl : s ≤ 1/2)
    (hd : Bornology.IsBounded Ω) (hn : Ω.Nonempty) (hg : LocalGraphs (frontier Ω))
    (hu : Whole s u) (hb : ∀ x, |u x| ≤ B) (he : 0 < ε) :
    ∃ v, Whole s v ∧ Matches (frontier Ω) 0 v ∧ energy s (u-v) < ε := by
  obtain ⟨hc,hn'⟩ := boundary_data hd hn
  obtain ⟨f,hf,⟨δ,hδ,ha⟩,he'⟩ := correction hs hl hc hn' hg hu hb he
  refine ⟨u-f,hu.sub hf,⟨δ,hδ,fun x hx => ?_⟩,by rwa [sub_sub_cancel]⟩
  rw [Pi.sub_apply,ha x hx,sub_self,Pi.zero_apply]

end NonLocalLib.Application.E8.Boundary
