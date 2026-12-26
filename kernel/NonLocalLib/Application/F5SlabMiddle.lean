module

public import NonLocalLib.Application.F5SlabTransfer
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Module

/-!
# F5, crossing the two caps near the midpoint
-/

@[expose] public section
noncomputable section

namespace NonLocalLib.Application.F5.ClassicalArea
open MeasureTheory Set Filter Topology Metric Module
open scoped RealInnerProductSpace ContDiff Classical

variable {n : ℕ}
local notation "X" => Space n
local notation "vol" => (volume : Measure (Space n))


variable {E F Ω : Set (Space n)} {x y z e v h p : Space n}
  {U V W : Space n → Space n} {f g q : Space n → ℝ}
  {A B C D L P M R r s t a c d ε δ η : ℝ}
  {b : OrthonormalBasis (Fin n) ℝ (Space n)}

def UnitBand (E : Set X) (e : X) (ε : ℝ) :=
  ∀ y ∈ ball 0 1, y ∈ frontier E → |⟪e,y⟫| ≤ ε

theorem UnitBand.compl (h : UnitBand E e ε) : UnitBand Eᶜ e ε := by
  intro y hy hz
  rw [frontier_compl] at hz
  exact h _ hy hz

theorem UnitBand.neg (h : UnitBand E e ε) : UnitBand E (-e) ε := by
  intro y hy hz
  simpa using h _ hy hz

theorem UnitBand.nn (h : UnitBand E e ε) (hx : (0:X) ∈ frontier E) : 0 ≤ ε :=
  (abs_nonneg _).trans (h _ (mem_ball_self one_pos) hx)

theorem small_overlap (hx : ‖x‖ ≤ 51/100) :
    closedBall (x:X) (9/20) ⊆ ball 0 1 := by
  intro y hy
  rw [mem_ball,dist_zero_right]
  linarith [norm_le_norm_sub_add y x,show ‖y-x‖ ≤ 9/20 by simpa [dist_eq_norm] using hy]

theorem UnitBand.center (h : UnitBand E e ε) (hx : ‖x‖ ≤ 51/100)
    (hx' : x ∈ frontier E) (hd : 2*ε ≤ δ*(9/20)) : Flat E x e (9/20) δ := by
  intro y hy hz
  have h₁ := abs_le.mp (h y (small_overlap hx hy) hz)
  have h₂ := abs_le.mp (h x (small_overlap hx (mem_closedBall_self (by norm_num))) hx')
  rw [height,inner_sub_right,abs_le]
  constructor <;> linarith

theorem middle_point (hu : ‖e‖ = 1) (h : UnitBand E e ε) (hx : ‖x‖ ≤ 51/100)
    (hx' : x ∈ frontier E) (hε : ε ≤ 1/1000)
    (ht : TopFree E 0 e (3/4) (2*ε)) (hl : LowFull E 0 e (3/4) (2*ε)) :
    ∃ z ∈ frontier E, dist z x ≤ 27/100 ∧ ‖z‖ ≤ 27/100 := by
  let y := (1/2:ℝ) • x
  let u := y - (1/100:ℝ) • e
  let v := y + (1/100:ℝ) • e
  let K := closedBall y (1/100)
  have hy : ‖y‖ = (1/2:ℝ)*‖x‖ := norm_smul_of_nonneg (by norm_num) _
  have h₁ : u ∈ K := by simp [K,u,norm_smul,hu]
  have h₂ : v ∈ K := by simp [K,v,dist_eq_norm,norm_smul,hu]
  have hsmall (z : X) (hz : z ∈ K) : ‖z‖ ≤ 27/100 := by
    have hh := dist_triangle z y 0
    rw [dist_zero_right,dist_zero_right] at hh
    linarith [mem_closedBall.mp hz]
  have hsub : K ⊆ closedBall (0:X) (3/4) := fun z hz =>
    mem_closedBall.mpr (by rw [dist_zero_right];linarith [hsmall _ hz])
  have he := abs_le.mp (h _ (small_overlap hx (mem_closedBall_self (by norm_num))) hx')
  have hu' : u ∈ E := by
    apply hl _ (hsub h₁)
    unfold u y
    rw [height,sub_zero,inner_sub_right,real_inner_smul_right,real_inner_smul_right,
      real_inner_self_eq_norm_sq,hu]
    linarith
  have hv' : v ∉ E := by
    apply ht _ (hsub h₂)
    unfold v y
    rw [height,sub_zero,inner_add_right,real_inner_smul_right,real_inner_smul_right,
      real_inner_self_eq_norm_sq,hu]
    linarith
  obtain ⟨z,hz,hz'⟩ := crosses (convex_closedBall _ _).isPreconnected h₁ h₂ hu' hv'
  have hxx : dist y x = ‖y‖ := by
    rw [dist_eq_norm,show y-x = -y by unfold y; module,norm_neg]
  exact ⟨z,hz',by linarith [mem_closedBall.mp hz,dist_triangle z y x],hsmall _ hz⟩

#print axioms middle_point

end NonLocalLib.Application.F5.ClassicalArea
