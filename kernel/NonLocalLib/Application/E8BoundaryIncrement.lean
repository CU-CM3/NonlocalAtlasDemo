module

public import NonLocalLib.Application.E8BoundaryDense
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# A two-step inequality for the mean squared translation difference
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

def inc (f : X → ℝ) (h x : X) := f (x+h)-f x

def movesq (f : X → ℝ) (h : X) := sq volume (inc f h)

theorem inc_lp (hf : MemLp f 2 volume) (h : X) : MemLp (inc f h) 2 volume :=
  (hf.comp_measurePreserving (measurePreserving_add_right volume h)).sub hf

theorem movesq_split (hf : MemLp f 2 volume) (h z : X) :
    movesq f h ≤ 2*(movesq f z + movesq f (z-h)) := by
  let F := fun x => inc f (z-h) (x+h)
  have hF : MemLp F 2 volume :=
    (inc_lp hf (z-h)).comp_measurePreserving (measurePreserving_add_right volume h)
  have hi := sq_int (inc_lp hf z)
  have hj := sq_int hF
  have he : movesq f (z-h) = sq volume F :=
    (integral_add_right_eq_self (μ:=volume) (fun x => inc f (z-h) x ^ 2) h).symm
  rw [he,movesq,movesq,sq,sq,sq,← integral_add hi hj,← integral_const_mul]
  refine integral_mono (sq_int (inc_lp hf h)) ((hi.add hj).const_mul 2) ?_
  intro x
  simp only [inc,F,show x+h+(z-h)=x+z by abel]
  linarith only [sq_nonneg (2*f (x+z)-f (x+h)-f x)]

def sectionSq (s : ℝ) (f : X → ℝ) (h : X) := ∫ x, jump s f (x,h)^2

theorem section_identity (s : ℝ) (f : X → ℝ) (h : X) :
    sectionSq s f h = movesq f h * ‖h‖^(-((n:ℝ)+2*s)) := by
  simp only [sectionSq,jump_sq,integral_mul_const,movesq,sq,inc]

theorem section_int (hf : Whole s f) :
    Integrable (sectionSq s f) ∧ (∫ h, sectionSq s f h) = sq (pairs n) (jump s f) :=
  ⟨(sq_int hf.diff).integral_prod_right,(integral_prod_symm _ (sq_int hf.diff)).symm⟩

theorem movesq_le (hs : 0 < s) (f : X → ℝ) (hh : ‖h‖ ≤ R) :
    movesq f h ≤ R^((n:ℝ)+2*s) * sectionSq s f h := by
  by_cases hz : h = 0
  · simp [hz,movesq,sectionSq,sq,inc,jump]
  have hp := norm_pos_iff.mpr hz
  have hd := Real.rpow_le_rpow hp.le hh (show (0:ℝ) ≤ (n:ℝ)+2*s by positivity)
  have ha := mul_le_mul_of_nonneg_right hd
    (show 0 ≤ sectionSq s f h from integral_nonneg fun _ => sq_nonneg _)
  refine le_trans (le_of_eq ?_) ha
  rw [section_identity,Real.rpow_neg hp.le]
  have hi := Real.rpow_pos_of_pos hp ((n:ℝ)+2*s)
  field_simp

end NonLocalLib.Application.E8.Boundary
