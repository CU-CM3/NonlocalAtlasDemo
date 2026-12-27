module

public import NonLocalLib.Application.E8BoundaryIncrement
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Integrating the translation bound over a ball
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

theorem vol_pos (ho : IsOpen Ω) (hb : Bornology.IsBounded Ω) (hn : Ω.Nonempty) :
    0 < volume.real Ω :=
  ENNReal.toReal_pos (ho.measure_pos volume hn).ne' hb.measure_lt_top.ne

def ballVolume (n : ℕ) := volume.real (ball (0 : Space n) 1)

theorem ballVolume_pos (n : ℕ) : 0 < ballVolume n :=
  vol_pos isOpen_ball isBounded_ball ⟨0,mem_ball_self one_pos⟩

theorem vol_scale [NeZero n] (hr : 0 ≤ r) :
    volume.real (ball (0 : X) r) = r^n * ballVolume n := by
  rw [measureReal_def,Measure.addHaar_ball volume _ hr,finrank_euclideanSpace_fin,
    ENNReal.toReal_mul,ENNReal.toReal_ofReal (by positivity)]
  rfl

theorem movesq_ball (hs : 0 < s) (hf : Whole s f) (h : X) :
    volume.real (ball (0:X) ‖h‖) * movesq f h ≤
      4 * (2*‖h‖)^((n:ℝ)+2*s) * sq (pairs n) (jump s f) := by
  let S := ball (0:X) ‖h‖
  let C := (2*‖h‖)^((n:ℝ)+2*s)
  let F := sectionSq s f
  let G := fun z => F (z-h)
  have hp : 0 ≤ C := by unfold C;positivity
  obtain ⟨hi,he⟩ := section_int hf
  have hj : Integrable G :=
    (measurePreserving_sub_right volume h).integrable_comp_of_integrable hi
  have ha : ∀ z, 0 ≤ F z := fun z => integral_nonneg fun _ => sq_nonneg _
  have hh : (∫ z, G z) = ∫ z, F z := integral_sub_right_eq_self F h
  obtain ⟨hm,hv⟩ := mark_int (S:=S) measurableSet_ball measure_ball_lt_top.ne
  have hl : ∀ z, mark S z * movesq f h ≤ (2*C) * (F z+G z) := by
    intro z
    by_cases hz : z ∈ S
    · rw [mark,indicator_of_mem hz,one_mul]
      have hu := mem_ball.mp hz
      rw [dist_zero_right] at hu
      have hz' : ‖z-h‖ ≤ 2*‖h‖ := (norm_sub_le z h).trans (by linarith)
      have ht : ‖z‖ ≤ 2*‖h‖ := by linarith [norm_nonneg h]
      refine (movesq_split hf.field h z).trans ?_
      rw [mul_assoc,mul_add C]
      exact mul_le_mul_of_nonneg_left (add_le_add (movesq_le hs f ht) (movesq_le hs f hz'))
        (by norm_num)
    rw [mark,indicator_of_notMem hz,zero_mul]
    exact mul_nonneg (by positivity) (add_nonneg (ha z) (ha (z-h)))
  have hu := integral_mono (hm.mul_const (movesq f h)) ((hi.add hj).const_mul (2*C)) hl
  rw [integral_mul_const,hv,integral_const_mul,integral_add' hi hj,hh] at hu
  unfold F at hu
  rw [he] at hu
  exact hu.trans_eq (by unfold C;ring)

end NonLocalLib.Application.E8.Boundary
