module

public import NonLocalLib.Application.C9EscapeNegative
public import NonLocalLib.Application.C10Translation
public import NonLocalLib.Application.C9DirectPoincare
public import NonLocalLib.Application.C9DirectLoads
public import NonLocalLib.Application.C9EmbeddingSobolev
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# C9 · Sobolev endpoint and its dual on bounded open sets
-/

@[expose] public section
noncomputable section

namespace NonLocalLib.Application.C9.Direct

open MeasureTheory Filter Topology Metric Set
open scoped ENNReal NNReal RealInnerProductSpace Classical

open NonLocalLib.Kernel NonLocalLib.Kernel.Translation NonLocalLib.Kernel.Fractional
open NonLocalLib.Application.C10 (grad normalization)
open NonLocalLib.Application.C10.Inversion hiding riesz
open NonLocalLib.Application.C10.Average
open scoped ContDiff
open Dirichlet Rotation Scale

variable {n : ℕ} {s p q : ℝ}
local notation "X" => Space n
variable {f : Space n → ℝ} {Ω : Set (Space n)}

variable [Fact (1 ≤ ENNReal.ofReal p)]

variable [NeZero n]


open NonLocalLib.Application.C9.Embedding

theorem controls_star (hs : 0 < s) (hl : s < 1) (hp : 1 < p)
    (hsub : s*p < n) : controls n p hs (starP n s p) := by
  obtain ⟨B,hB,h⟩ := sobolev_graph hs hl hp hsub
  refine ⟨B * ‖field n hs hl hp‖,fun u => ?_⟩
  rw [state_eq hs hl hp]
  obtain ⟨hi,hb⟩ := h _ (chart_XS hs hl hp u)
  rw [← field_eq] at hb
  rw [mul_assoc]
  exact ⟨hi,hb.trans (mul_le_mul_of_nonneg_left ((field n hs hl hp).le_opNorm u) hB.le)⟩

def admissible (Ω : Set X) (s p : ℝ) (g : X → ℝ) :=
  ∃ (q : ℝ) (Q : ℝ≥0∞), ENNReal.ofReal q ≤ Q ∧ MemLp g Q (volume.restrict Ω) ∧
    (p.HolderConjugate q ∨ s*p < n ∧ (starP n s p).HolderConjugate q)

theorem body_load (hs : 0 < s) (hl : s < 1) (hp : 1 < p)
    (ho : IsOpen Ω) (hb : Bornology.IsBounded Ω) (hg : admissible Ω s p f) :
    ∃ L : LpR n p →L[ℝ] ℝ, ∀ u, L u = ∫ x in Ω, f x * smoothOp n p hs u x := by
  obtain ⟨q,Q,hq,hi,ht⟩ := hg
  have : IsFiniteMeasure (volume.restrict Ω) := by
    constructor
    rw [Measure.restrict_apply_univ]
    exact hb.measure_lt_top
  have hgi : InP q (Ω.indicator f) :=
    (memLp_indicator_iff_restrict ho.measurableSet.nullMeasurableSet).mpr (hi.mono_exponent hq)
  have he : ∃ r, controls n p hs r ∧ r.HolderConjugate q := by
    rcases ht with h | ⟨hsub,h⟩
    · exact ⟨_,controls_self n p hs,h⟩
    · exact ⟨_,controls_star hs hl hp hsub,h⟩
  obtain ⟨r,hr,h⟩ := he
  obtain ⟨L,hL⟩ := continuous_load hr h hgi
  refine ⟨L,fun u => ?_⟩
  rw [hL,← integral_indicator ho.measurableSet]
  exact integral_congr_ae (ae_of_all _ fun x => (Set.indicator_mul_left Ω f
    (smoothOp n p hs u) (i:=x)).symm)

end NonLocalLib.Application.C9.Direct
