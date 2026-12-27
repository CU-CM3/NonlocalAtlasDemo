module

public import NonLocalLib.Application.C13CompactPath
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# C13 · Euler equation for minimizers throughout the allowed growth range
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.C13.Compact
open MeasureTheory Filter Topology Set Metric
open Real
open scoped ENNReal NNReal Classical BigOperators

open NonLocalLib.Kernel
open C9 C9.Scale C9.Dirichlet C9.Rotation C9.Embedding
open scoped ContDiff RealInnerProductSpace

variable {n : ℕ} {s t r p q a b c C ε δ : ℝ}
local notation "X" => Space n
variable {u v f k : Space n → ℝ} {Ω : Set (Space n)}

variable [Fact (1 ≤ ENNReal.ofReal p)] [NeZero n]

open C13.Piola C13.Variation
local notation "M" => MatrixSpace n
variable {U V g : Space n → Space n} {A B : Space n → MatrixSpace n}
  {W : Density n} {α : ℝ} {h₀ : Space n → ℝ}

def Attains (W : Density n) (s p : ℝ) [Fact (1 ≤ ENNReal.ofReal p)]
    (Ω : Set X) (g U : X → X) (A : X → M) :=
  InClass s p Ω g U A ∧ ∀ Z D, InClass s p Ω g Z D →
    (∫ x, W.W x (U x,A x)) ≤ ∫ x, W.W x (Z x,D x)

theorem energy (hs : 0 < s) (hl : s < 1) (hp : 1 < p)
    (ha : p ≤ α) (he : s*p < n → α ≤ starP n s p)
    (h : Regular W p α c h₀) (u : Rows s p U A) :
    Integrable (fun x => W.W x (U x,A x)) :=
  finite_energy h (one_pos.trans hp) ((one_pos.trans hp).trans_le ha)
    (u.integrability hs hl hp ha he) u.gradient

-- claim: C13-t6-2@1
/-- Bellido, Cueto and Mora-Corral (2020), Theorem 6.2, p. 979.
In the graph realization of Hˢᵖ, minimizers satisfy (58) in the sense of
(59). The growth exponent can reach np/(n-sp) for sp < n and can be
arbitrarily large and finite for sp ≥ n. All admissible energies are
integrable by the embedding proved above. -/
theorem euler (hs : 0 < s) (hl : s < 1) (hp : 1 < p)
    (ha : p ≤ α) (he : s*p < n → α ≤ starP n s p) (o : IsOpen Ω)
    (h : Regular W p α c h₀) (m : Attains W s p Ω g U A) :
    InClass s p Ω g U A ∧ Equilibrium W s Ω U A := by
  refine ⟨m.1,?_⟩
  have hu := m.1.1.integrability hs hl hp ha he
  have hp₀ := one_pos.trans hp
  intro V d k' z
  have hv : MemLp V (ENNReal.ofReal α) volume := d.continuous.memLp_of_hasCompactSupport k'
  obtain ⟨b,L,l⟩ := gradient_info hs hl hp d k'
  obtain ⟨K,kb⟩ := k'.exists_bound_of_continuous d.continuous
  exact first_variation h hp₀ (hp₀.trans_le ha) hu hv m.1.1.gradient b
    (fun x => (kb x).trans (le_max_left K L)) (fun x => (l x).trans (le_max_right K L))
    (fun t => m.2 _ _ (m.1.shift o hs hl hp d k' z t))

#print axioms euler

end NonLocalLib.Application.C13.Compact
