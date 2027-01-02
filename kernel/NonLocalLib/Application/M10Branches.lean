module

public import NonLocalLib.Application.M10Observations
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# M10, convergence along subsequences and the full-family criterion

Every sequence of positive parameters approaching zero has a subsequence
on which both auxiliary fields are constant. On the family of nonzero
constant phases a weak auxiliary limit requires eventual agreement of
the selected signs.
-/

@[expose] public section
noncomputable section

namespace NonLocalLib.Application.M10.Flow

open MeasureTheory Filter Topology Metric Set
open scoped ENNReal NNReal RealInnerProductSpace Classical

open Function

open NonLocalLib.Kernel ConservedPhase TorusFields AbsoluteGraph RadialMass

variable {d : ℕ}

open SelectionLimit PhaseTests

structure Branch (d : ℕ) (r : ℕ → ℝ) (s : ℝ) : Prop where
  radii : Tendsto r atTop (𝓝[>] 0)
  phase : Tendsto (fun n => line 2 ((start d (r n),0) : Jet d)) atTop
    (𝓝 (line 2 ((limitPhase d,0) : Jet d)))
  localLaw : LocalSolution (limitPhase d) (steady d 0 s)
  fields : ∀ n t, (path d (r n)).m t = (steady d 0 s).m t ∧
    (path d (r n)).q t = (steady d 0 s).q t ∧
    (path d (r n)).dm t = (steady d 0 s).dm t

theorem branch {r : ℕ → ℝ} {s : ℝ} (hr : Tendsto r atTop (𝓝[>] 0))
    (hs : s = 1 ∨ s = -1) (h : ∀ n, side (r n) = s) : Branch d r s := by
  have h₀ : Supports 0 s := AbsoluteGraph.zero.mpr (by rcases hs with rfl|rfl <;> norm_num)
  refine ⟨hr,(phase_limit d).h1.comp hr,local_steady h₀,?_⟩
  intro n t
  simp [steady,path,flat,h n]

def Branches (d : ℕ) : Prop :=
  Branch d (SelectionLimit.seq 0) 1 ∧ Branch d (SelectionLimit.seq 1) (-1) ∧
  ∀ r : ℕ → ℝ, Tendsto r atTop (𝓝[>] 0) →
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ s, (s = 1 ∨ s = -1) ∧ Branch d (r ∘ φ) s

theorem branches (d : ℕ) : Branches d := by
  refine ⟨branch (seq_limit 0) (Or.inl rfl) positive_side,
    branch (seq_limit 1) (Or.inr rfl) negative_side,?_⟩
  intro r hr
  obtain ⟨φ,hφ,s,hs,hf⟩ := side_extraction hr
  exact ⟨φ,hφ,s,hs,branch (hr.comp hφ.tendsto_atTop) hs hf⟩

def SignCriterion (d : ℕ) : Prop :=
  ∀ u q : ℝ → ℝ, (∀ᶠ ε in 𝓝[>] 0, u ε ≠ 0 ∧ Supports (u ε) (q ε)) →
    ((∃ v, weakLimit (fun ε => line 2 (Const (prob d) (q ε))) v) ↔
    ∃ s : ℝ, (s = 1 ∨ s = -1) ∧ ∀ᶠ ε in 𝓝[>] 0, q ε = s)

theorem sign_criterion (d : ℕ) : SignCriterion d := by
  intro u q h
  exact stabilizes (observe d) (Const (prob d)) (observe_const d) h

end NonLocalLib.Application.M10.Flow
