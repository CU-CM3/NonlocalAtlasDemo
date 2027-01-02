module

public import NonLocalLib.Application.E8PathsEvolution
public import NonLocalLib.Application.B8JumpSigns
public import Mathlib.Analysis.SpecialFunctions.Arsinh
public import NonLocalLib.Application.E8PulseSemigroup
public import NonLocalLib.Application.E8PulseEscape
public import NonLocalLib.Application.E8PulseTest
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# E8 · A noncompact contractive semigroup on the interval
-/

@[expose] public section
noncomputable section

namespace NonLocalLib.Application.E8.Pulse

open MeasureTheory Filter Topology Metric Set
open scoped ENNReal NNReal RealInnerProductSpace Classical

open NonLocalLib.Kernel NonLocalLib.Kernel.JumpForm NonLocalLib.Kernel.MintyStep
open NonLocalLib.Application.B8.Jump NonLocalLib.Application.B7.Flow

variable {α c M T r : ℝ}

variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
    {J : X →L[ℝ] H}

open NonLocalLib.Application.E8.Boundary (clip clip_bound clip_eq clip_lip)
open Real (sinh arsinh)
variable {k : ℕ} {a b : ℝ}

variable {x y p q : X} {u w : ℝ → X} {g f : H}

variable {S R : ℝ → X → X}

theorem Semiflow.near (hS : Semiflow J S) (t : ℝ) (x : X) : Near J t x (S t x) := by
  intro T z w hw ht
  rw [← hS.agrees hw t ht]
  exact hS.bound t ht.1 x z

theorem Semiflow.unique (hS : Semiflow J S) (hR : Semiflow J R) (hj : Realizes α c J) :
    ∀ t ≥ 0, S t = R t := by
  intro t ht
  exact funext fun x => (hS.near t x).unique (hR.near t x) hj ht

def Failure (α c : ℝ) (J : X →L[ℝ] H) :=
  Realizes α c J ∧ Dense (initial J : Set X) ∧
  (∀ x ∈ initial J, ∀ T > 0, ∃ u, Solution J T x u ∧ Tested α c T J u) ∧
  ∃ S, Semiflow J S ∧ (∀ R, Semiflow J R → ∀ t ≥ 0, S t = R t) ∧
    ∀ T > 0, ∀ K : Set X, IsCompact K →
      ∃ x u, UnitData J x ∧ Solution J T x u ∧ Tested α c T J u ∧ S T x ∉ K

theorem failure (hj : Realizes α c J) : Failure α c J := by
  obtain ⟨S,hS⟩ := semigroup hj
  refine ⟨hj,dense hj,?_,S,hS,fun _ hR => hS.unique hR hj,?_⟩
  · intro x hx T ht
    obtain ⟨p,g,k,hp,hk⟩ := regular hj hx
    obtain ⟨u,hu,_⟩ := evolve hj ht hk hp
    exact ⟨u,hu,hu.test hj ht⟩
  · intro T ht K hK
    obtain ⟨x,u,hx,hu,he⟩ := escape hj ht K hK
    exact ⟨x,u,hx,hu,hu.test hj ht,by rw [hS.agrees hu T ⟨ht.le,le_rfl⟩]; exact he⟩

-- claim: E8-t2-2@2
/-- Theorem 2.2, general smooth nonlinearities. On (0,1) the restricted
operator with any positive normalization and order 0 < s < 1/2 gives
a contracting evolution for arsinh which fails compactness at every
positive time, already on unit data admitting strong solutions. -/
theorem noncompact {s : ℝ} (hs : 0 < s) (hs' : s < 1/2) (hc : 0 < c) :
    Allowed arsinh ∧
      ∃ (Y : Type) (_ : NormedAddCommGroup Y) (_ : InnerProductSpace ℝ Y)
        (_ : CompleteSpace Y) (J : Y →L[ℝ] H), Failure (2*s) c J := by
  obtain ⟨Y,g,i,d,J,h⟩ := realize (α := 2*s) (by positivity) (by linarith) hc
  exact ⟨allowed,Y,g,i,d,J,failure h⟩

#print axioms noncompact

end NonLocalLib.Application.E8.Pulse
