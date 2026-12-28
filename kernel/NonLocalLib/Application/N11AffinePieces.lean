module

public import NonLocalLib.Application.N11CellShift
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# N11 · Combining nonnegative cell pieces without a vertex degree factor

The sums and the squared sums agree almost everywhere because cell
interiors are disjoint. Cross correlations contribute with a favorable sign.
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.N11.Critical

open MeasureTheory Real Set Filter
open NonLocalLib.Kernel.BondScale hiding energy

variable {d : ℕ} {u : Space d → ℝ} {h r : ℝ}

structure Split (u : Space d → ℝ) (h : ℝ) where
  cells : ℕ
  center : Fin cells → Space d
  part : Fin cells → Space d → ℝ
  piece : ∀ i, Piece (part i) (center i) h
  total : ∀ᵐ x ∂volume, u x = ∑ i, part i x
  squares : ∀ᵐ x ∂volume, u x^2 = ∑ i, (part i x)^2

theorem Split.mass_sum (s : Split u h) :
    mass u = ∑ i, mass (s.part i) := by
  unfold mass
  rw [integral_congr_ae s.squares,integral_finsetSum _ (fun i _ => (s.piece i).square.finite)]

theorem Split.nonneg (s : Split u h) : ∀ᵐ x ∂volume, 0 ≤ u x := by
  filter_upwards [s.total] with x hx
  rw [hx]
  exact Finset.sum_nonneg fun i _ => (s.piece i).nonneg _

theorem Split.products (s : Split u h) (hu : Square u) (z : Space d) :
    ∑ i, correlate (s.part i) z ≤ correlate u z := by
  have hi (i) (_ : i ∈ Finset.univ) := prod_int (s.piece i).square z
  unfold correlate
  rw [← integral_finsetSum _ hi]
  refine integral_mono_ae (integrable_finsetSum _ hi) (prod_int hu z) ?_
  have e : ∀ᵐ x ∂volume, u (x+z) = ∑ i, s.part i (x+z) :=
    (measurePreserving_add_right volume z).quasiMeasurePreserving.ae s.total
  filter_upwards [s.total,e] with x hx hz
  change (∑ i, s.part i x * s.part i (x+z)) ≤ u x * u (x+z)
  rw [hx,hz,Finset.sum_mul]
  exact Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left
    (Finset.single_le_sum (f:=fun j => s.part j (x+z))
      (fun j _ => (s.piece j).nonneg _) (Finset.mem_univ i)) ((s.piece i).nonneg _)

theorem Split.correlation (s : Split u h) (hu : Square u) (z : Space d)
    (hr : 0 < r) (hr1 : r < 1) (hz : ‖z‖ ≤ r*h) :
    (1-r)^(d+2)*mass u ≤ correlate u z := by
  rw [s.mass_sum,Finset.mul_sum]
  exact (Finset.sum_le_sum fun i _ => (s.piece i).correlation z hr hr1 hz).trans
    (s.products hu z)

theorem mass_nonnegative (u : Space d → ℝ) : 0 ≤ mass u :=
  integral_nonneg fun _ => sq_nonneg _

-- claim: N11-t5@1
/-- First-order translation control of the squared difference for a
piecewise affine nodal field, including its possible exterior jump.
Each nonnegative cell piece is extended by zero and has an inball of
radius h. The estimate has no factor for the number of incident cells. -/
theorem Split.shift_linear (s : Split u h) (hu : Square u)
    (hh : 0 < h) (z : Space d) (hz : ‖z‖ ≤ h) :
    shift univ u z ≤ (2 * ((d:ℝ)+2) * mass u) * (‖z‖/h) := by
  have hn := mass_nonnegative u
  by_cases he : z = 0
  · subst z
    simp [shift,increment]
  let r := ‖z‖/h
  have hr : 0 < r := div_pos (norm_pos_iff.mpr he) hh
  have h1 : r ≤ 1 := (div_le_one hh).mpr hz
  have heq : ‖z‖ ≤ r*h := le_of_eq (div_mul_cancel₀ _ hh.ne').symm
  change shift univ u z ≤ 2 * ((d:ℝ)+2) * mass u * r
  rcases lt_or_eq_of_le h1 with ht|ht
  · have hi := s.correlation hu z hr ht heq
    have hl := one_add_mul_le_pow (show (-2:ℝ) ≤ -r by linarith) (d+2)
    rw [← sub_eq_add_neg] at hl
    push_cast at hl
    rw [shift_correlation hu]
    linarith only [(mul_le_mul_of_nonneg_right hl hn).trans hi]
  rw [ht,mul_one]
  refine (shift_bound hu MeasurableSet.univ z).trans (mul_le_mul_of_nonneg_right ?_ hn)
  linarith [show (0:ℝ) ≤ d by positivity]

namespace Split
#print axioms mass_sum
#print axioms products
#print axioms shift_linear
end Split
end NonLocalLib.Application.N11.Critical
