module

public import NonLocalLib.Application.E8BoundaryCopies
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Volume estimate on a single chart

Pack ⌊1/δ⌋+1 disjoint translates of the tube into one fixed ball. This also works in dimension one.
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.E8.Boundary
open MeasureTheory Filter Topology Set Metric
open Real
open scoped ENNReal NNReal Classical BigOperators

open scoped RealInnerProductSpace ContDiff
open C10 (Space)
open NonLocalLib.Kernel

variable {n : ℕ} {s a d r R B t δ ε K L : ℝ} {k m : ℕ}
local notation "X" => Space n

variable {u f g : Space n → ℝ} {x y v c h : Space n} {Ω S : Set (Space n)}

def Thin (S : Set X) (K : ℝ) :=
  0 ≤ K ∧ ∀ δ : ℝ, 0 < δ → δ ≤ 1 → volume.real (thickening δ S) ≤ K*δ

theorem Patch.thin (hp : Patch S v L) (hb : Bornology.IsBounded S) : ∃ K, Thin S K := by
  obtain ⟨b,hb'⟩ := (isBounded_iff_subset_closedBall (0 : X)).mp hb
  let F := closedBall (0 : X) (b+1+(1+2*L)*2)
  refine ⟨volume.real F,measureReal_nonneg,?_⟩
  intro δ hd he
  let m := ⌊1/δ⌋₊+1
  have hm : 1 ≤ (m:ℝ)*δ := by
    apply (div_le_iff₀ hd).mp
    simp only [m,Nat.cast_add,Nat.cast_one]
    exact (Nat.lt_floor_add_one (1/δ)).le
  let U := copy S v L δ
  let I := Finset.range m
  have hdj : (I : Set ℕ).PairwiseDisjoint U := by
    intro i _ j _ hij
    rcases lt_or_gt_of_ne hij with h|h
    · exact hp.separate hd h
    · exact (hp.separate hd h).symm
  have hmU : ∀ i ∈ I, MeasurableSet (U i) := by
    intro i _
    exact isOpen_thickening.measurableSet.preimage (by fun_prop)
  have hv : ∀ i, volume (U i) = volume (thickening δ S) :=
    fun _ => measure_preimage_add_right _ _ _
  have hf : ∀ i ∈ I, volume (U i) ≠ ⊤ := by
    intro i _
    rw [hv]
    exact hb.thickening.measure_lt_top.ne
  have hu : ⋃ i ∈ I, U i ⊆ F := by
    apply iUnion₂_subset
    intro i hi
    exact hp.confined hd he hb' (Finset.mem_range.mp hi)
  have h := measureReal_mono (μ := volume) hu measure_closedBall_lt_top.ne
  rw [measureReal_biUnion_finset hdj hmU hf] at h
  have hvr (i : ℕ) : volume.real (U i) = volume.real (thickening δ S) := by
    simp only [measureReal_def,hv]
  simp only [hvr,Finset.sum_const,I,Finset.card_range,nsmul_eq_mul] at h
  have h1 := mul_le_mul_of_nonneg_right hm (show 0 ≤ volume.real (thickening δ S) from measureReal_nonneg)
  linarith only [h1,mul_le_mul_of_nonneg_right h hd.le]

end NonLocalLib.Application.E8.Boundary
