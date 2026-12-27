module

public import NonLocalLib.Application.C9EmbeddingLimit
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The whole-space fractional Sobolev inequality at p star
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.C9.Embedding
open MeasureTheory Filter Topology Set Metric
open Real
open scoped ENNReal NNReal Classical BigOperators

open scoped FourierTransform RealInnerProductSpace ComplexConjugate SchwartzMap
open NonLocalLib.Kernel

variable {n : ℕ} {s a b c C t r : ℝ}
local notation "X" => Space n

open Scale Dirichlet Rotation
open C10.Inversion hiding riesz
open scoped ContDiff

variable {u f v : Space n → ℝ} {z w : Space n → ℂ} {p q : ℝ≥0∞}

open C10.Average

variable {U V W : Field n} {T : Field n →L[ℝ] Field n}

variable [Fact (1 ≤ ENNReal.ofReal r)]

variable [NeZero n]


/-- An element of the graph completion with the given scalar representative.
By Scale.XS.unique its vector coordinate is uniquely determined by u. -/
def Realizes (s : ℝ) (u : X → ℝ) (z : Graph n r) : Prop :=
  XS s z ∧ (z.fst : X → ℝ) =ᵐ[volume] u

theorem sobolev_graph (hs : 0 < s) (hl : s < 1) (hr : 1 < r) (hsub : s*r < n) :
    ∃ B : ℝ, 0 < B ∧ ∀ z : Graph n r, XS s z →
      InP (starP n s r) z.fst ∧ size (starP n s r) z.fst ≤ B * ‖z.snd‖ := by
  obtain ⟨B,hB,h⟩ := test_sobolev hs hl hr hsub
  refine ⟨B,hB,?_⟩
  intro z hz
  have hq := one_pos.trans (hr.trans (star_gt hr hs hsub))
  have he := pass_weight (C:=B) hq (v:=fun _ : X => (1:ℝ)) measurable_const
    (by simpa only [one_mul] using h) hz
  simpa only [one_mul] using he

-- claim: C9-t1-8@1
/-- Theorem 1.8. The exponent is n r / (n - s r). Both global
integrability and the estimate are conclusions for every Bessel potential.
The vector norm is in L^r with the Euclidean fiber norm. -/
theorem fractional_sobolev (hs : 0 < s) (hl : s < 1) (hr : 1 < r) (hsub : s*r < n) :
    ∃ B : ℝ, 0 < B ∧ ∀ u : X → ℝ, BesselRange s u (ENNReal.ofReal r) →
      ∃ z : Graph n r, Realizes s u z ∧ InP (starP n s r) u ∧
        size (starP n s r) u ≤ B * ‖z.snd‖ := by
  obtain ⟨B,hB,h⟩ := sobolev_graph hs hl hr hsub
  refine ⟨B,hB,?_⟩
  intro u hu
  obtain ⟨z,⟨hz,he⟩,_⟩ := (bessel_graph hs hl hr u).mp hu
  obtain ⟨hi,hb⟩ := h z hz
  exact ⟨z,⟨hz,he⟩,hi.ae_eq he,by rw [← size_congr _ he];exact hb⟩

#print axioms fractional_sobolev

end NonLocalLib.Application.C9.Embedding
