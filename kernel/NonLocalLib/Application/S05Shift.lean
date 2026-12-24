module

public import NonLocalLib.Application.S05Weight
public import NonLocalLib.Kernel.SupportedShift
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# S05 · A direct one-dimensional bound for the reference energy

Use the displacement estimate on fields vanishing off (-1,1), with
support width two and horizon bounded by one.
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.S05.Reconstruction
open MeasureTheory Set Filter Topology NonLocalLib.Kernel

abbrev massSq (u : ℝ → ℝ) := SupportedShift.massSq volume u
abbrev jumpSq (u : ℝ → ℝ) := SupportedShift.edge u
abbrev jumps (u : ℝ → ℝ) := SupportedShift.jumps volume u

variable {u : ℝ → ℝ} {δ : ℝ} {μ : Measure ℝ}

theorem reference_control (h : Half μ δ) (small : δ ≤ 1)
    (zero : ∀ y, y ∉ Ioo (-1:ℝ) 1 → u y = 0)
    (i0 : Integrable (fun x => (u x)^2))
    (iS : ∀ᵐ s ∂μ, Integrable (jumpSq u s)) (ij : Integrable (jumps u) μ) :
    massSq u ≤ 9 * (2 * ∫ s, jumps u s ∂μ) := by
  have inside (x : ℝ) (hx : u x ≠ 0) : x ∈ Ioo (-1:ℝ) 1 :=
    Classical.byContradiction fun hn => hx (zero x hn)
  have narrow : SupportedShift.Narrow u 2 := by
    intro x y hx hy
    have a := inside x hx
    have b := inside y hy
    rw [Real.norm_eq_abs]
    exact abs_lt.mpr ⟨by linarith [a.2,b.1],by linarith [a.1,b.2]⟩
  have support : ∀ᵐ s ∂μ, ‖s‖ ≤ 1 := by
    filter_upwards [h.support] with s hs
    rw [Real.norm_eq_abs,abs_of_nonneg hs.1]
    exact hs.2.trans small
  have normsq : (fun s : ℝ => ‖s‖^2) = (fun s => s^2) := by
    ext s
    rw [Real.norm_eq_abs,sq_abs]
  have mom := SupportedShift.poincare volume (by norm_num : (0:ℝ) ≤ 2)
    narrow support (by rw [normsq];exact h.square) i0 iS ij
  rw [normsq,h.mass] at mom
  unfold massSq jumps
  linarith only [mom]

end NonLocalLib.Application.S05.Reconstruction
