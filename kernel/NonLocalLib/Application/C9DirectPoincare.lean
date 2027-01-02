module

public import NonLocalLib.Application.C9EscapeNegative
public import NonLocalLib.Application.C10Translation
public import NonLocalLib.Application.C9DirectIncrement
public import NonLocalLib.Application.C9DirectCoordinates
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# C9 · Poincaré inequality for the full graph with zero exterior values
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


def zeroOff (Ω : Set X) (u : LpR n p) : Prop := ∀ᵐ x, x ∉ Ω → u x = 0

theorem disjoint_shift (hΩ : Bornology.IsBounded Ω) :
    ∃ h : X, ∀ x ∈ Ω, x+h ∉ Ω := by
  obtain ⟨R,hR,hb⟩ := hΩ.exists_pos_norm_le
  let h := (3*R) • C10.Inversion.axis n
  have he : ‖h‖ = 3*R := by
    unfold h
    rw [norm_smul,C10.Inversion.unit,Real.norm_of_nonneg (by positivity),mul_one]
  refine ⟨h,fun x hx hx' => ?_⟩
  have ha := norm_sub_le (x+h) x
  rw [add_sub_cancel_left,he] at ha
  linarith only [ha,hR,hb x hx,hb _ hx']

omit [NeZero n] in
theorem away {h : X} (hh : ∀ x ∈ Ω, x+h ∉ Ω)
    {u : LpR n p} (hu : zeroOff Ω u) : ‖u‖ ≤ ‖translate p h u - u‖ := by
  apply Lp.norm_le_norm_of_ae_le
  filter_upwards [Lp.coeFn_sub (translate p h u) u,translate_ae h u,hu,
    (measurePreserving_add_right volume h).quasiMeasurePreserving.ae hu] with x he ht hx hx'
  rw [he,Pi.sub_apply,ht]
  by_cases ho : x ∈ Ω
  · rw [hx' (hh x ho),zero_sub,norm_neg]
  · rw [hx ho,norm_zero]; exact norm_nonneg _

theorem state_eq (hs : 0 < s) (hl : s < 1) (hp : 1 < p) (u : LpR n p) :
    smoothOp n p hs u = (chart n hs hl hp u).fst := rfl

theorem poincare (hs : 0 < s) (hl : s < 1) (hp : 1 < p) (hΩ : Bornology.IsBounded Ω) :
    ∃ K : ℝ, 0 < K ∧ ∀ u : LpR n p, zeroOff Ω (smoothOp n p hs u) →
      ‖smoothOp n p hs u‖ ≤ K * ‖field n hs hl hp u‖ := by
  obtain ⟨h,hh⟩ := disjoint_shift hΩ
  refine ⟨_,coefficient_pos hs hl h,fun u hu => ?_⟩
  rw [field_eq,state_eq hs hl hp]
  rw [state_eq hs hl hp] at hu
  exact (away hh hu).trans (increment hs hl h (chart_XS hs hl hp u))

end NonLocalLib.Application.C9.Direct
