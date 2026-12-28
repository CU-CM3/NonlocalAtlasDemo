module

public import NonLocalLib.Application.H7FifthSegment

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# H7 · The two strongly continuous one-sided translation semigroups
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.H7.Fifth
open NonLocalLib.Application.H7.OneSided
open Real Filter Topology Set MeasureTheory
open scoped RealInnerProductSpace ComplexConjugate NNReal
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  {T U : E →ₗ[ℂ] E} {f g u v : E} {z w : ℂ} {K d θ α τ t R r φ : ℝ}
open NonLocalLib.Application.H9Continue
open NonLocalLib.Kernel.SectorIntegral
open Direction Power UnitGrid
open NonLocalLib.Application.H7Continue (b)
variable {X H Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [FiniteDimensional ℝ Y]
  {a : X →ₗ[ℝ] X →ₗ[ℝ] ℝ} {i : X →ₗ[ℝ] H} {V : Submodule ℝ X}
  {B s c F : ℝ} {m : X →ₗ[ℝ] X}
variable {Z : Coordinates H E}
open Slide
variable [CompleteSpace H] {L : Direction i m}
  {Rgt : Direction i (LinearMap.id-m)} {e k : H}
  {m' : X →ₗ[ℝ] X} {M : Direction i m'}
variable {N : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {p q a₀ b₀ r₀ : ℝ}
namespace Interval
namespace Physical


def move (t : ℝ) : Pivot →L[ℝ] Pivot := cut.comp
  ((shiftLine t).toContinuousLinearMap.comp extendIsometry.toContinuousLinearMap)

theorem move_value (t : ℝ) (u : Pivot) : ∀ᵐ x ∂Slide.segment,
    move t u x = (Ioc (0:ℝ) 1).indicator u (x-t) := by
  have he := (measurePreserving_sub_right (volume : Measure ℝ) t).quasiMeasurePreserving.ae
    (extend_value u)
  filter_upwards [restrict_value (shiftLine t (extend u)),ae_restrict_of_ae (shift_value t (extend u)),
    ae_restrict_of_ae he] with x hx hs hn
  exact hx.trans (hs.trans hn)

theorem move_norm (t : ℝ) (u : Pivot) : ‖move t u‖ ≤ ‖u‖ := by
  refine (restrict_short (shiftLine t (extend u))).trans_eq ?_
  rw [(shiftLine t).norm_map,extend_norm]

theorem move_zero (u : Pivot) : move 0 u = u := by
  apply Lp.ext
  filter_upwards [move_value 0 u,ae_restrict_mem measurableSet_Ioc] with x he hx
  rw [he,sub_zero,indicator_of_mem hx]

theorem move_vanish (ht : 1 ≤ t ∨ t ≤ -1) (u : Pivot) : move t u = 0 := by
  apply Lp.ext
  filter_upwards [move_value t u,ae_restrict_mem measurableSet_Ioc,
    Lp.coeFn_zero ℝ 2 Slide.segment] with x he hx hz
  rw [he,hz,indicator_of_notMem]
  · rfl
  simp only [mem_Ioc] at hx ⊢
  grind

theorem move_add (ht : (0 ≤ t ∧ 0 ≤ r) ∨ (t ≤ 0 ∧ r ≤ 0)) (u : Pivot) :
    move t (move r u) = move (t+r) u := by
  have he := (measurePreserving_sub_right (volume : Measure ℝ) t).quasiMeasurePreserving.ae
    (ae_imp_of_ae_restrict (move_value r u))
  apply Lp.ext
  filter_upwards [move_value t (move r u),move_value (t+r) u,ae_restrict_mem measurableSet_Ioc,
    ae_restrict_of_ae he] with x hg hh hx hv
  rw [hg,hh]
  by_cases h : x-t ∈ Ioc (0:ℝ) 1
  · rw [indicator_of_mem h,hv h,sub_sub]
  have h' : x-(t+r) ∉ Ioc (0:ℝ) 1 := by
    simp only [mem_Ioc] at hx h ⊢
    grind
  rw [indicator_of_notMem h,indicator_of_notMem h']

theorem move_continuous (u : Pivot) : Continuous (fun t => move t u) :=
  cut.continuous.comp (shift_continuous (extend u))

def forward : Slide Pivot where
  move := move
  zero := move_zero
  vanish _ ht := move_vanish (.inl ht)
  add _ _ ht hr := move_add (.inl ⟨ht,hr⟩)
  cont := move_continuous
  short _ _ := move_norm _

def backward : Slide Pivot where
  move t := move (-t)
  zero u := by rw [neg_zero,move_zero]
  vanish _ ht := move_vanish (.inr (neg_le_neg ht))
  add t r ht hr u := by
    rw [neg_add]
    exact move_add (.inr ⟨neg_nonpos.mpr ht,neg_nonpos.mpr hr⟩) u
  cont u := (move_continuous u).comp continuous_neg
  short _ _ := move_norm _

#print axioms forward
#print axioms backward

end Physical

end Interval

end NonLocalLib.Application.H7.Fifth
