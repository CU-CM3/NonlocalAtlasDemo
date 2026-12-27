module

public import NonLocalLib.Application.C13CompactFinite
public import NonLocalLib.Application.C13CompactLinear
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Signed graph coordinates for the vector-valued fractional gradient

C13 (2020), p. 959, identifies this space with the Bessel potential space and states smooth density in Proposition 2.1(a). The graph is the closure of the actual smooth gradients. On tests we also have the principal-value formula in Variation.smooth_rep.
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

/-- The graph-norm realization of Hˢᵖ, one scalar component at a time.
The sign converts the C9 gradient to the prefactor of C13 Definition 2.1. -/
def Rows (s p : ℝ) [Fact (1 ≤ ENNReal.ofReal p)] (U : X → X) (A : X → M) : Prop :=
  ∀ i : Fin n, ∃ z : Graph n p, XS s z ∧
    (z.fst : X → ℝ) =ᵐ[volume] (fun x => U x i) ∧
    ∀ᵐ x ∂volume, ∀ j, A x (i,j) = -(z.snd x j)

theorem Rows.integrability (hu : Rows s p U A) (hs : 0 < s) (hl : s < 1) (hp : 1 < p)
    (ha : p ≤ α) (he : s*p < n → α ≤ starP n s p) :
    MemLp U (ENNReal.ofReal α) volume := by
  apply memLp_piLp_iff.mpr
  intro i
  obtain ⟨z,hz,heq,_⟩ := hu i
  exact (graph_mem hs hl hp ha he hz).ae_eq heq

omit [NeZero n] in
theorem Rows.gradient (hu : Rows s p U A) : MemLp A (ENNReal.ofReal p) volume := by
  apply memLp_piLp_iff.mpr
  intro ij
  obtain ⟨z,_,_,hg⟩ := hu ij.1
  apply (memLp_piLp_iff.mp (Lp.memLp z.snd) ij.2).neg.ae_eq
  filter_upwards [hg] with x hx
  exact (hx ij.2).symm

theorem rows_test (hs : 0 < s) (hl : s < 1) (hp : 1 < p)
    (hd : ContDiff ℝ ∞ V) (hc : HasCompactSupport V) :
    Rows s p V (testGradient s V) := by
  intro i
  obtain ⟨d,k'⟩ := coord_smooth hd hc i
  obtain ⟨z,h1,h2⟩ := test_exists hs hl hp d k'
  refine ⟨z,subset_closure (show Test s z from ⟨_,d,k',h1,h2⟩),?_,?_⟩
  · filter_upwards [h1] with x hx
    rw [hx,coord,coordinate]
  filter_upwards [h2] with x hx
  intro j
  change Ds s (coord V i) x j = _
  rw [signed_grad hs,hx]
  rfl

end NonLocalLib.Application.C13.Compact
