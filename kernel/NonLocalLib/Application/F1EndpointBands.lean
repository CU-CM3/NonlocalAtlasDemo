module

public import NonLocalLib.Application.F1EndpointLevels
public import NonLocalLib.Application.F1EndpointCut
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Height truncations consume disjoint parts of a jump
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.F1.Endpoint
open MeasureTheory Filter Topology Set Metric
open Real
open scoped ENNReal NNReal Classical BigOperators

variable {d : ℕ} {p s q θ r a b c x y z t : ℝ} {k n : ℕ}
variable {u : ℕ → ℝ}
open Finset

def band (a b x : ℝ) := max (x-a) 0 - max (x-b) 0

theorem band_low (h : a ≤ b) (hx : x ≤ a) : band a b x = 0 := by
  rw [band,max_eq_right (sub_nonpos.mpr hx),max_eq_right (sub_nonpos.mpr (hx.trans h)),sub_zero]

theorem band_high (h : a ≤ b) (hx : b ≤ x) : band a b x = b-a := by
  rw [band,max_eq_left (sub_nonneg.mpr (h.trans hx)),max_eq_left (sub_nonneg.mpr hx)]
  ring

theorem band_mono (h : a ≤ b) : Monotone (band a b) := by
  intro x y e
  have k (z : ℝ) : band a b z = max (min z b-a) 0 := by
    rcases le_total z b with l|l
    · rw [band,min_eq_left l,max_eq_right (sub_nonpos.mpr l),sub_zero]
    rw [band_high h l,min_eq_right l,max_eq_left (sub_nonneg.mpr h)]
  rw [k,k]
  exact max_le_max (sub_le_sub_right (min_le_min e le_rfl) _) le_rfl

theorem bands (u : ℕ → ℝ) (x : ℝ) (n : ℕ) :
    ∑ j ∈ range n, band (u j) (u (j+1)) x =
      max (x-u 0) 0 - max (x-u n) 0 :=
  sum_range_sub' (fun j => max (x-u j) 0) n

theorem split_nonneg (h : Monotone u) (e : y ≤ x) (n : ℕ) :
    ∑ j ∈ range n, |band (u j) (u (j+1)) x-band (u j) (u (j+1)) y| ≤ x-y := by
  have p (j : ℕ) := band_mono (h (Nat.le_succ j)) e
  simp_rw [abs_of_nonneg (sub_nonneg.mpr (p _))]
  rw [sum_sub_distrib,bands,bands]
  have g := max_le_max (sub_le_sub_right e (u n)) (le_refl (0:ℝ))
  have f : max (x-u 0) 0 ≤ x-y+max (y-u 0) 0 := max_le
    (by linarith [le_max_left (y-u 0) 0]) (by linarith [le_max_right (y-u 0) 0])
  linarith

theorem split_bands (h : Monotone u) (x y : ℝ) (n : ℕ) :
    ∑ j ∈ range n, |band (u j) (u (j+1)) x-band (u j) (u (j+1)) y| ≤ |x-y| := by
  rcases le_total y x with e|e
  · exact (split_nonneg h e n).trans (le_abs_self _)
  · simp_rw [abs_sub_comm (band _ _ x) (band _ _ y),abs_sub_comm x y]
    exact (split_nonneg h e n).trans (le_abs_self _)

end NonLocalLib.Application.F1.Endpoint
