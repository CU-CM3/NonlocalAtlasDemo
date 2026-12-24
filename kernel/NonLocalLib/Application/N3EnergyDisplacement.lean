module

public import NonLocalLib.Application.N3EnergyShort
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# N3 · Short bonds in the translated comparison

Moving the translated test back to the original base point
expresses the near part as a monotone clipping inequality.
On its support the quadratic penalty encounters both
orientations, so its paired second difference is explicit.
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.N3.Mixed
open MeasureTheory Set Filter Topology Function NonLocalLib.Kernel.HalfRow
open scoped Classical NNReal

local notation "J" => Ioo (0 : ℝ) 1

open NonLocalLib.Kernel.BondScale NonLocalLib.Kernel.Isotropic
open NonLocalLib.Kernel
open Module

local notation "μ" => volume.restrict J
local notation "L" => Ico (0 : ℝ) 1

variable {x R y h s ε M B δ : ℝ} {k v η : ℝ → ℝ}

theorem penalty_bond (w : Window x R) (hd : 0 < δ) (hs : s ∈ Icc 0 δ) (small : s ≤ R)
    (hη : Supported η x R) (he : ZeroTest δ k η)
    (hz : Square (restrictBody δ (penalty x ε B))) :
    bond δ (restrictBody δ (penalty x ε B)) η s =
      -(2*B)*s^2 * ∫ y in J, η y := by
  rw [(jump_formula hd hs hz he).2,← integral_const_mul]
  apply setIntegral_congr_fun measurableSet_Ioo
  intro t ht
  dsimp only
  by_cases he' : η t = 0
  · simp [he']
  have ht' : |t-x| < R := lt_of_not_ge (mt (hη t) he')
  have h' : t-s ∈ J := w.interior _ (by
    obtain ⟨l,u⟩ := abs_lt.mp ht'
    rw [abs_le]
    constructor <;> linarith [hs.1])
  have le := (sub_pos.mp h'.1).le
  rw [HalfRow.jump,ite_eq_left le]
  unfold penalty
  ring

theorem clip_monotone_product (a b : ℝ) : 0 ≤ (a-b)*(clip a-clip b) := by
  rcases le_total a b with ab|ba
  · exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr ab) (sub_nonpos.mpr (clip_mono ab))
  exact mul_nonneg (sub_nonneg.mpr ba) (sub_nonneg.mpr (clip_mono ba))

theorem increment_comparison (w : Window x R) (hd : 0 < δ)
    (hη : Supported η x R) (e : η = probe v x ε B h) (hh : |h| ≤ R) (hs : |s| ≤ R)
    (y : ℝ) :
    increment (body δ) v s y * increment (body δ) η s y +
      increment (body δ) (restrictBody δ (penalty x ε B)) s y * increment (body δ) η s y ≤
      increment (body δ) v s (y+h) * increment (body δ) (move h η) s (y+h) := by
  by_cases active : η y ≠ 0 ∨ η (y+s) ≠ 0
  · have a := w.pair_body hd hη hs active hh
    have b := w.pair_body hd hη hs active (b := 0) (by rw [abs_zero];exact w.radius.le)
    simp only [add_zero] at b
    simp only [increment,a.1,a.2,b.1,b.2,and_self,↓reduceIte,restrict_val _ b.1,
      restrict_val _ b.2,move,add_sub_cancel_right,show y+h+s-h = y+s by ring,e,probe]
    have h' := clip_monotone_product (excess v x ε B h (y+s)) (excess v x ε B h y)
    unfold excess at h' ⊢
    rw [show y+s+h = y+h+s by ring] at h' ⊢
    linarith only [h']
  push Not at active
  have a : increment (body δ) η s y = 0 := by simp [increment,active.1,active.2]
  have b : increment (body δ) (move h η) s (y+h) = 0 := by
    simp [increment,move,show y+h+s-h = y+s by ring,active.1,active.2]
  simp [a,b]

theorem short_gap (w : Window x R) (hd : δ ∈ Ioc (0:ℝ) 1)
    (hη : Supported η x R) (e : η = probe v x ε B h) (hh : |h| ≤ R)
    (hs : s ∈ Icc 0 δ) (small : s ≤ R) (hv : Square v)
    (he : ZeroTest δ k η) (he' : ZeroTest δ k (move h η)) :
    bond δ v η s + (-(2*B) * ∫ y in J, η y) * s^2 ≤ bond δ v (move h η) s := by
  let z := restrictBody δ (penalty x ε B)
  have hz : Square z := (penalty_regular w hd.2 ε B).square
  have i := increment_square hv δ s
  have a := i.product (increment_square he.square δ s)
  have b := (increment_square hz δ s).product (increment_square he.square δ s)
  have c := i.product (increment_square he'.square δ s)
  have h₀ : bond δ v η s + bond δ z η s ≤ bond δ v (move h η) s := by
    unfold bond
    rw [← integral_add a b]
    conv_rhs => rw [← integral_add_right_eq_self _ h]
    apply integral_mono (a.add b) (c.comp_add_right h)
    exact increment_comparison w hd.1 hη e hh (by rw [abs_of_nonneg hs.1];exact small)
  unfold z at h₀
  rw [penalty_bond w hd.1 hs small hη he hz] at h₀
  linarith only [h₀]

#print axioms short_gap

end NonLocalLib.Application.N3.Mixed
