module

public import NonLocalLib.Application.G7ProfileGraph
public import Mathlib.Analysis.Fourier.AddCircle
public import NonLocalLib.Application.G7Probe
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# G7 · Good samples meet both deterministic hypotheses
-/

@[expose] public section
noncomputable section

namespace NonLocalLib.Application.G7.Endpoint

open MeasureTheory Filter Topology Metric Set
open scoped ENNReal NNReal RealInnerProductSpace Classical

open NonLocalLib.Kernel NonLocalLib.Application.G7.Calder Real

variable {h : ℝ} {n : ℕ} {z : Fin n → UnitAddCircle}

theorem margin (hh : 0 < h) (ht : h ≤ 1) {A m : ℝ} (hm : h/4 ≤ m)
    (he : |A-n*m| ≤ n*h^2/64) : n*h/8 ≤ A := by
  have hsq : h^2 ≤ h := by nlinarith
  have hc := mul_le_mul_of_nonneg_left hsq (Nat.cast_nonneg (α:=ℝ) n)
  have ha := mul_le_mul_of_nonneg_left hm (Nat.cast_nonneg (α:=ℝ) n)
  have hb : 0 ≤ n*h := by positivity
  linarith [(abs_le.mp he).1]

theorem dense (hh : 0 < h) (ht : h ≤ 1) (ha : accurate z h) : populated z h := by
  intro i hi
  have he := ha (.inl ⟨i,hi⟩)
  change |(∑ j, seen h (node h i) (z j)) - n*(∫ y, seen h (node h i) y ∂law)| ≤ _ at he
  rw [seen_num] at he
  exact margin hh ht (seen_mass hh ht _).ge he

theorem equal_mass (hh : 0 < h) (ht : h ≤ 1) (ha : accurate z h) : even z h := by
  have he (b : Bool) :
      |charge z h b - n*(∫ y, link h 0 y ∂law)| ≤ n*h^2/64 := by
    rw [← translation h (loc b)]
    exact ha (.inr b)
  refine ⟨margin hh ht (link_mass hh ht _) (he false),
    margin hh ht (link_mass hh ht _) (he true),?_⟩
  obtain ⟨ha',hb'⟩ := abs_le.mp (he false)
  obtain ⟨hc',hd'⟩ := abs_le.mp (he true)
  apply abs_le.mpr
  constructor <;> linarith

end NonLocalLib.Application.G7.Endpoint
