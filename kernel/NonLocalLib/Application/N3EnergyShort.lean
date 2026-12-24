module

public import NonLocalLib.Application.N3EnergyWindow
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# N3 · Control of a translated test at short displacements

The comparison is confined to a compact subinterval.
A bond meeting the support and its translate both have
endpoints in the physical interval. The increment of the
clipped test is controlled by three ordinary increments.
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

variable {x R y h b s ε M B δ : ℝ} {v η : ℝ → ℝ}

theorem Window.center (w : Window x R) : x ∈ J :=
  w.interior _ (by rw [sub_self,abs_zero];linarith [w.radius])

theorem Window.pair (w : Window x R) (hη : Supported η x R) (hs : |s| ≤ R)
    (active : η y ≠ 0 ∨ η (y+s) ≠ 0) (hb : |b| ≤ R) :
    y+b ∈ J ∧ y+b+s ∈ J := by
  have t : |y-x| ≤ 2*R := by
    rcases active with t|t
    · have hy := lt_of_not_ge (mt (hη y) t)
      linarith [w.radius]
    · have hy := lt_of_not_ge (mt (hη (y+s)) t)
      rw [abs_le]
      obtain ⟨a,c⟩ := abs_lt.mp hy
      obtain ⟨d,e⟩ := abs_le.mp hs
      constructor <;> linarith
  obtain ⟨a,c⟩ := abs_le.mp t
  obtain ⟨d,e⟩ := abs_le.mp hs
  obtain ⟨f,g⟩ := abs_le.mp hb
  constructor <;> apply w.interior <;> rw [abs_le] <;> constructor <;> linarith [w.radius]

theorem Window.pair_body (w : Window x R) (hd : 0 < δ) (hη : Supported η x R)
    (hs : |s| ≤ R) (active : η y ≠ 0 ∨ η (y+s) ≠ 0) (hb : |b| ≤ R) :
    y+b ∈ body δ ∧ y+b+s ∈ body δ := by
  have a := w.pair hη hs active hb
  have u := Ioo_subset_Ico_self.trans (left_subset hd)
  exact ⟨u a.1,u a.2⟩

theorem penalty_regular (w : Window x R) (hd : δ ≤ 1) (ε B : ℝ) :
    BodyRegular δ (penalty x ε B) := by
  refine ⟨by unfold penalty;fun_prop,|B| * 4,by positivity,fun y hy z hz => ?_⟩
  have a := body_subset hd hy
  have c := body_subset hd hz
  have e : penalty x ε B z - penalty x ε B y = B * (z+y-2*x) * (z-y) := by
    unfold penalty
    ring
  rw [e,abs_mul,abs_mul]
  have b : |z+y-2*x| ≤ 4 := by
    rw [abs_le]
    constructor <;> linarith [a.1,a.2,c.1,c.2,w.center.1,w.center.2]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left b (abs_nonneg _)) (abs_nonneg _)

theorem clip_triple (a b c d : ℝ) :
    (clip a - clip b)^2 ≤ 3*(c^2 + d^2 + ((a-b)-c+d)^2) := by
  have h := pow_le_pow_left₀ (abs_nonneg _) (clip_contract a b) 2
  rw [sq_abs,sq_abs] at h
  have e := sq_nonneg (c+d)
  have f := sq_nonneg (c-((a-b)-c+d))
  have g := sq_nonneg (d+((a-b)-c+d))
  linarith only [h,e,f,g]

theorem increment_penalty (w : Window x R) (hd : 0 < δ)
    (sup : Supported (probe v x ε B h) x R) (hs : |s| ≤ R) (hh : |h| ≤ R)
    (b y : ℝ) :
    increment (body δ) (move b (probe v x ε B h)) s y ^ 2 ≤ 3*(
      increment (body δ) v s (y-b+h) ^ 2 + increment (body δ) v s (y-b) ^ 2 +
      increment (body δ) (restrictBody δ (penalty x ε B)) s (y-b) ^ 2) := by
  by_cases active : probe v x ε B h (y-b) ≠ 0 ∨ probe v x ε B h (y-b+s) ≠ 0
  · obtain ⟨h₁,h₂⟩ := w.pair_body hd sup hs active hh
    have a := w.pair_body hd sup hs active (b := 0) (by rw [abs_zero];exact w.radius.le)
    simp only [add_zero] at a
    simp only [increment,h₁,h₂,a.1,a.2,and_self,↓reduceIte,restrict_val _ a.1,restrict_val _ a.2]
    split
    · simp only [move,probe,show y+s-b = y-b+s by ring]
      refine (clip_triple _ _ (v (y-b+h+s)-v (y-b+h)) (v (y-b+s)-v (y-b))).trans_eq ?_
      unfold excess
      rw [show y-b+s+h = y-b+h+s by ring]
      ring
    · rw [zero_pow (by decide : 2 ≠ 0)];positivity
  push Not at active
  have e : increment (body δ) (move b (probe v x ε B h)) s y = 0 := by
    simp [increment,move,show y+s-b = y-b+s by ring,active.1,active.2]
  rw [e,zero_pow (by decide : 2 ≠ 0)]
  positivity

#print axioms increment_penalty

end NonLocalLib.Application.N3.Mixed
