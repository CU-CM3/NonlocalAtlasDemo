module

public import NonLocalLib.Application.F4FurtherSelected
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# F4, level-set iteration in the unit ball

A ball close to the boundary is moved inward and reduced in proportion
to its distance from the preceding low level. Its twelvefold dilation
is still available for the viscosity inequality.
-/

@[expose] public section
noncomputable section

namespace NonLocalLib.Application.F4.Weak
open MeasureTheory Set Filter Topology Metric Module
open scoped RealInnerProductSpace ContDiff Classical
open Viscosity

variable {n : ℕ}
local notation "X" => Space n
local notation "vol" => (volume : Measure (Space n))

variable {u : Space n → ℝ} {M h c : ℝ}

def level (u : X → ℝ) (h : ℝ) := ball (0:X) 1 ∩ {x | h < u x}

theorem level_open (hu : ∀ x ∈ ball (0:X) 2, LowerSemicontinuousAt u x) (h : ℝ) :
    IsOpen (level u h) := by
  rw [isOpen_iff_mem_nhds]
  intro x hx
  exact inter_mem (isOpen_ball.mem_nhds hx.1)
    (hu x (ball_subset_ball (by norm_num : (1:ℝ) ≤ 2) hx.1) h hx.2)

theorem find_ball (hu : ∀ x ∈ ball (0:X) 2, LowerSemicontinuousAt u x)
    (hzero : u 0 ≤ h) {x : X} (hx : x ∈ level u h) :
    ∃ y : X, ∃ r : ℝ, 0 < r ∧ r ≤ 1 ∧ dist x y < 3*r ∧
      ball y r ⊆ level u h ∧ closedBall y (12*r) ⊆ ball (0:X) 2 ∧
      ∃ z, dist z y ≤ 11*r ∧ u z ≤ h := by
  let L := {y | u y ≤ h}
  have hL : L.Nonempty := ⟨0,hzero⟩
  have ho : 0 < infDist x L := by
    apply (infDist_pos_iff_notMem_closure hL).mp
    intro h'
    obtain ⟨z,hz,hz'⟩ := _root_.mem_closure_iff.mp h' _ (level_open hu h) hx
    exact (not_lt.mpr (show u z ≤ h from hz')) hz.2
  let d := min (3/4) (infDist x L)
  have hd : 0 < d := lt_min (by norm_num) ho
  have hd' : d ≤ 3/4 := min_le_left _ _
  have hd'' : d ≤ infDist x L := min_le_right _ _
  let y := (1-d/4) • x
  have hnorm : ‖x‖ < 1 := by simpa using hx.1
  have hy : ‖y‖ < 1-d/4 := by
    have hh : 0 < 1-d/4 := by linarith
    rw [show y = (1-d/4) • x from rfl,norm_smul,Real.norm_eq_abs,abs_of_pos hh]
    exact mul_lt_of_lt_one_right hh hnorm
  have hxy : dist x y < d/4 := by
    rw [dist_eq_norm,show x-y = (d/4) • x by rw [show y = (1-d/4) • x from rfl,sub_smul,one_smul,
      sub_sub_cancel], norm_smul,Real.norm_eq_abs,abs_of_pos (by positivity)]
    exact mul_lt_of_lt_one_right (by positivity) hnorm
  refine ⟨y,d/8,by positivity,by linarith,by linarith,?_,?_,?_⟩
  · intro z hz
    have hz' := mem_ball.mp hz
    refine ⟨mem_ball.mpr ?_,show h < u z from ?_⟩
    · linarith [dist_triangle z y 0,dist_zero_right y]
    · by_contra! h'
      have hi := hd''.trans (infDist_le_dist_of_mem (x := x) (show z ∈ L from h'))
      linarith [dist_triangle x y z,dist_comm z y]
  · intro z hz
    exact mem_ball.mpr (by linarith [mem_closedBall.mp hz,dist_triangle z y 0,dist_zero_right y])
  · rcases le_total (3/4) (infDist x L) with h'|h'
    · exact ⟨0,by rw [dist_zero_left]; linarith [show d = 3/4 from min_eq_left h'],hzero⟩
    · obtain ⟨z,hz,hz'⟩ := (infDist_lt_iff (x := x) hL).mp
        (show infDist x L < 9*d/8 by linarith [show d = infDist x L from min_eq_right h'])
      exact ⟨z,by linarith [dist_triangle z x y,dist_comm z x],hz⟩

/-- Point-to-measure estimate available after scaling on the indicated balls. -/
def Reach (u : X → ℝ) (M c : ℝ) :=
  ∀ h : ℝ, 1 ≤ h → ∀ y : X, ∀ r : ℝ, 0 < r → r ≤ 1 →
  closedBall y (12*r) ⊆ ball (0:X) 2 →
  (∃ z, dist z y ≤ 11*r ∧ u z ≤ h) →
    c * r ^ n ≤ volume.real (ball y r ∩ {z | u z ≤ M*h})

def ratio (n : ℕ) (c : ℝ) := (5^n * V n) / (5^n * V n + c)

theorem ratio_mem (n : ℕ) (hc : 0 < c) : ratio n c ∈ Ioo 0 1 := by
  unfold ratio
  have hv := V_pos n
  exact ⟨by positivity,(div_lt_one (by positivity)).mpr (lt_add_of_pos_right _ hc)⟩

theorem level_step (hu : ∀ x ∈ ball (0:X) 2, LowerSemicontinuousAt u x)
    (hz : u 0 ≤ 1) (hM : 1 < M) (hc : 0 < c) (hd : Reach u M c) (hh : 1 ≤ h) :
    volume.real (level u (M*h)) ≤ ratio n c * volume.real (level u h) := by
  let H := level u (M*h)
  let E := level u h \ H
  have hsub : H ⊆ level u h := fun z hz' =>
    ⟨hz'.1, lt_of_le_of_lt (le_mul_of_one_le_left (by linarith) hM.le) hz'.2⟩
  have hm : MeasurableSet H := (level_open hu _).measurableSet
  have he : MeasurableSet E := (level_open hu _).measurableSet.diff hm
  have hf : vol (level u h) ≠ ⊤ := measure_ne_top_of_subset inter_subset_left measure_ball_ne_top
  have hf' : vol E ≠ ⊤ := measure_ne_top_of_subset sdiff_subset hf
  choose y r hr using fun x : H => find_ball hu (hz.trans hh) (hsub x.property)
  have hd' (i : H) : c * (r i)^n ≤ volume.real (E ∩ ball (y i) (r i)) := by
    obtain ⟨hi,hr',_,hi',hii,hlow⟩ := hr i
    refine (hd _ hh _ _ hi hr' hii hlow).trans (measureReal_mono ?_
      (measure_ne_top_of_subset inter_subset_left hf'))
    intro z h'
    exact ⟨⟨hi' h'.1,fun hz' => not_lt.mpr (show u z ≤ M*h from h'.2) hz'.2⟩,h'.1⟩
  have hcov : H ⊆ ⋃ i : H, ball (y i) (3*r i) := by
    intro z hz'
    exact mem_iUnion.mpr ⟨⟨z,hz'⟩,mem_ball.mpr (hr ⟨z,hz'⟩).2.2.1⟩
  have hh' := family_cover hm he hf' (by norm_num : (0:ℝ) < 3) (by norm_num : (0:ℝ) < 2)
    hc (fun i => (hr i).1) hd' (fun _ _ _ h' => h') hcov
  dsimp only [E] at hh'
  rw [measureReal_sdiff hsub hm hf,show (3:ℝ)+2 = 5 by norm_num] at hh'
  unfold ratio
  have hv := V_pos n
  rw [div_mul_eq_mul_div,le_div_iff₀ (by positivity)]
  change volume.real H * _ ≤ _
  linarith

theorem geometric_levels (hu : ∀ x ∈ ball (0:X) 2, LowerSemicontinuousAt u x)
    (hz : u 0 ≤ 1) (hM : 1 < M) (hc : 0 < c) (hd : Reach u M c) (k : ℕ) :
    volume.real (level u (M^k)) ≤ V n * ratio n c ^ k := by
  induction k with
  | zero =>
    rw [pow_zero,pow_zero,mul_one]
    exact measureReal_mono inter_subset_left measure_ball_ne_top
  | succ k ih =>
    rw [pow_succ',pow_succ',← mul_assoc,mul_comm (V n),mul_assoc]
    exact (level_step hu hz hM hc hd (one_le_pow₀ hM.le)).trans
      (mul_le_mul_of_nonneg_left ih (ratio_mem n hc).1.le)

#print axioms geometric_levels

end NonLocalLib.Application.F4.Weak
