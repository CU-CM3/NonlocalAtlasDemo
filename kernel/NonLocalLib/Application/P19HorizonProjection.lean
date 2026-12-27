module

public import NonLocalLib.Application.P19HorizonLine
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Coercivity of a single axial increment, with the length of the step restored
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.P19.Horizon
open MeasureTheory Filter Topology Set Metric
open Real
open scoped ENNReal NNReal Classical BigOperators

open scoped RealInnerProductSpace
open NonLocalLib.Kernel

variable {n : ℕ} {R δ A B K t : ℝ}
local notation "X" => Space n

variable {D : Set (Space n)} {u : Space n → Space n} {v : Space n → ℝ}
variable {ξ h : Space n} {J f : ℝ → ℝ}


def direction (ξ : X) := ‖ξ‖⁻¹ • ξ

def along (u : X → X) (ξ x : X) := ⟪u x,direction ξ⟫

def axialSq (δ : ℝ) (u : X → X) (ξ x : X) := axial δ u (ξ,x)^2

def steps (B w : ℝ) := ⌊2*B/w⌋₊+1

theorem step_bounds (hB : 0 < B) (hw : 0 < t) :
    2*B < (steps B t:ℝ)*t ∧ (steps B t:ℝ)*t ≤ 2*B+t := by
  unfold steps
  rw [Nat.cast_add,Nat.cast_one]
  refine ⟨(div_lt_iff₀ hw).mp (Nat.lt_floor_add_one _),?_⟩
  rw [add_mul,one_mul]
  exact add_le_add_left ((le_div_iff₀ hw).mp (Nat.floor_le (by positivity))) _

theorem axial_line (δ : ℝ) (u : X → X) (ξ : X) :
    axialSq δ u ξ = line (along u ξ) (δ • ξ) := by
  funext x
  simp only [axialSq,axial,jump,line,along,direction,inner_sub_left]

theorem axial_int (hu : MemLp u 2 volume) (δ : ℝ) (ξ : X) :
    Integrable (axialSq δ u ξ) := by
  have h : MemLp (along u ξ) 2 volume := hu.inner_const _
  have h' := (h.comp_measurePreserving (measurePreserving_add_right volume (δ • ξ))).sub h
  rw [axial_line]
  exact (memLp_two_iff_integrable_sq h'.aestronglyMeasurable).mp h'

theorem along_confined (hu : Confined B u) (ξ : X) : Confined B (along u ξ) := by
  intro x hx
  rw [along,hu x hx,inner_zero_left]

def costFactor (B δ : ℝ) := (2*B/δ+1)^2

theorem projected (hu : MemLp u 2 volume) (hB : 0 < B) (hc : Confined B u)
    (hd : 0 < δ) (hξ : 0 < ‖ξ‖) (hl : ‖ξ‖ ≤ 1) :
    (∫ x, ⟪u x,ξ⟫^2) ≤ costFactor B δ * ∫ x, axialSq δ u ξ x := by
  have hw : ‖δ • ξ‖ = δ * ‖ξ‖ := by rw [norm_smul,Real.norm_of_nonneg hd.le]
  obtain ⟨hm,hm'⟩ := step_bounds hB (mul_pos hd hξ)
  let m := steps B (δ * ‖ξ‖)
  have h : 2*B < (m:ℝ) * ‖δ • ξ‖ := by rw [hw];exact hm
  have hi := axial_int hu δ ξ
  rw [axial_line] at hi
  have L := line_int hi (along_confined hc ξ) h
  rw [← axial_line] at L
  have ht : ‖ξ‖*(m:ℝ) ≤ 2*B/δ+1 := by
    calc
      _ ≤ 2*B/δ+‖ξ‖ := by
        apply le_of_mul_le_mul_left _ hd
        rw [mul_add,mul_div_cancel₀ _ hd.ne',← mul_assoc,mul_comm _ (m:ℝ)]
        exact hm'
      _ ≤ _ := by linarith
  have eq (x : X) : ⟪u x,ξ⟫^2 = ‖ξ‖^2 * (along u ξ x)^2 := by
    rw [along,direction,real_inner_smul_right,← mul_pow,mul_inv_cancel_left₀ hξ.ne']
  simp_rw [eq,integral_const_mul]
  refine (mul_le_mul_of_nonneg_left L (sq_nonneg _)).trans ?_
  rw [← mul_assoc,← mul_pow]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) ht 2)
    (integral_nonneg fun x => sq_nonneg _)

end NonLocalLib.Application.P19.Horizon
