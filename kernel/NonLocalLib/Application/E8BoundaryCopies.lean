module

public import NonLocalLib.Application.E8BoundaryGraph
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Disjoint translates of a thin neighborhood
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

def copy (S : Set X) (v : X) (L δ : ℝ) (i : ℕ) :=
  (fun x => x + ((i:ℝ)*spacing L δ) • v) ⁻¹' thickening δ S

theorem Patch.separate (hp : Patch S v L) (hd : 0 < δ) {i j : ℕ} (hij : i < j) :
    Disjoint (copy S v L δ i) (copy S v L δ j) := by
  apply Set.disjoint_left.mpr
  intro x hi hj
  have hL := hp.slope
  have hs : 0 < spacing L δ := by unfold spacing;positivity
  let t : ℝ := ((j:ℝ)-i)*spacing L δ
  have ht : spacing L δ ≤ t := by
    have he : (i:ℝ)+1 ≤ j := by exact_mod_cast Nat.succ_le_iff.mpr hij
    exact le_mul_of_one_le_left hs.le (by linarith)
  have hu : x + ((i:ℝ)*spacing L δ) • v + t • v ∈ thickening δ S := by
    rw [add_assoc,← add_smul,show (i:ℝ)*spacing L δ+t = (j:ℝ)*spacing L δ by unfold t;ring]
    exact hj
  exact ((ht.trans (le_abs_self t)).not_gt (hp.close hi hu))

theorem Patch.confined (hp : Patch S v L) (hd : 0 < δ) (he : δ ≤ 1)
    (hb : S ⊆ closedBall 0 B) {i : ℕ} (hi : i < ⌊1/δ⌋₊+1) :
    copy S v L δ i ⊆ closedBall 0 (B+1+(1+2*L)*2) := by
  intro x hx
  obtain ⟨y,hy,ht⟩ := mem_thickening_iff.mp
    (show x + ((i:ℝ)*spacing L δ) • v ∈ thickening δ S from hx)
  have hin : (i:ℝ)*δ ≤ 1 := by
    apply (le_div_iff₀ hd).mp
    exact (Nat.cast_le.mpr (Nat.le_of_lt_succ hi)).trans (Nat.floor_le (by positivity))
  have hv : ‖((i:ℝ)*spacing L δ) • v‖ ≤ (1+2*L)*2 := by
    have hL := hp.slope
    rw [norm_smul,hp.unit,mul_one,Real.norm_of_nonneg (by unfold spacing;positivity)]
    unfold spacing
    nlinarith only [mul_le_mul_of_nonneg_right hin (show 0 ≤ (1+2*L)*2 by positivity)]
  have hyb := mem_closedBall.mp (hb hy)
  rw [mem_closedBall,dist_zero_right]
  have hu := dist_triangle (x + ((i:ℝ)*spacing L δ) • v) y 0
  rw [dist_zero_right] at hu
  have ha := norm_sub_le (x + ((i:ℝ)*spacing L δ) • v) (((i:ℝ)*spacing L δ) • v)
  rw [add_sub_cancel_right] at ha
  linarith

end NonLocalLib.Application.E8.Boundary
