module

public import NonLocalLib.Application.G7ProfileGraph
public import Mathlib.Analysis.Fourier.AddCircle
public import NonLocalLib.Application.G7CubicData
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# G7 · Successive windows along a complete turn of the circle
-/

@[expose] public section
noncomputable section

namespace NonLocalLib.Application.G7.Endpoint

open MeasureTheory Filter Topology Metric Set
open scoped ENNReal NNReal RealInnerProductSpace Classical

open NonLocalLib.Kernel NonLocalLib.Application.G7.Calder Real

def count (h : ℝ) := ⌈4/h⌉₊

variable {h : ℝ}
theorem mesh (hh : 0 < h) (ht : h ≤ 1) :
    0 < count h ∧ 4 ≤ count h * h ∧ count h * h ≤ 5 := by
  have hp := Nat.le_ceil (4/h)
  have hq := Nat.ceil_lt_add_one (show 0 ≤ 4/h by positivity)
  unfold count
  exact ⟨by exact_mod_cast (lt_of_lt_of_le (by positivity : 0 < 4/h) hp),
    (div_le_iff₀ hh).mp hp,by nlinarith [div_mul_cancel₀ 4 hh.ne']⟩

def node (h : ℝ) (i : ℕ) : UnitAddCircle := ↑((i:ℝ)/count h)

theorem close {x y : ℝ} (ht : h ≤ 1) (ha : 0 ≤ x-y) (hb : x-y ≤ h/4) :
    dist (x:UnitAddCircle) ↑y ≤ h/4 := by
  have he : |x-y| ≤ |(1:ℝ)|/2 := by rw [abs_of_nonneg ha,abs_one]; linarith
  rw [dist_eq_norm,← AddCircle.coe_sub,(AddCircle.norm_coe_eq_abs_iff 1 one_ne_zero).mpr he,
    abs_of_nonneg ha]
  exact hb

theorem adjacent (hh : 0 < h) (ht : h ≤ 1) (i : ℕ) :
    dist (node h (i+1)) (node h i) ≤ h/4 := by
  obtain ⟨hp,he,_⟩ := mesh hh ht
  have hk : 0 < (count h:ℝ) := by exact_mod_cast hp
  unfold node
  apply close ht <;> rw [← sub_div,Nat.cast_add,Nat.cast_one,add_sub_cancel_left]
  · positivity
  exact (div_le_iff₀ hk).mpr (by nlinarith)

theorem covering (hh : 0 < h) (ht : h ≤ 1) (x : UnitAddCircle) :
    ∃ i < count h, dist x (node h i) ≤ h/4 := by
  obtain ⟨hp,he,_⟩ := mesh hh ht
  have hk : 0 < (count h:ℝ) := by exact_mod_cast hp
  obtain ⟨t,⟨ht0,ht1⟩,rfl⟩ := AddCircle.eq_coe_Ico x
  have htk := mul_nonneg ht0 hk.le
  refine ⟨⌊t*count h⌋₊,(Nat.floor_lt htk).mpr (by nlinarith),close ht ?_ ?_⟩
  · exact sub_nonneg.mpr ((div_le_iff₀ hk).mpr (Nat.floor_le htk))
  rw [sub_le_comm,le_div_iff₀ hk]
  nlinarith [Nat.lt_floor_add_one (t*count h)]

variable {n : ℕ} (z : Fin n → UnitAddCircle)

def window (h : ℝ) (i : ℕ) : Finset (Fin n) :=
  Finset.univ.filter (fun j => dist (z j) (node h i) ≤ h/8)

theorem distance {i : ℕ} {j : Fin n} (hj : j ∈ window z h i) :
    dist (z j) (node h i) ≤ h/8 := (Finset.mem_filter.mp hj).2

def populated (h : ℝ) : Prop :=
  ∀ i < count h, (n:ℝ)*h/8 ≤ (window z h i).card

theorem nonempty (hn : 0 < n) (hh : 0 < h) (hp : populated z h)
    {i : ℕ} (hi : i < count h) : (window z h i).Nonempty := by
  apply Finset.card_pos.mp
  exact_mod_cast lt_of_lt_of_le (by positivity : 0 < (n:ℝ)*h/8) (hp i hi)

end NonLocalLib.Application.G7.Endpoint
