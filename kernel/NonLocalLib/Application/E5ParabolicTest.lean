module

public import NonLocalLib.Application.E6Jump
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Testing oriented pressure gaps by compactly localized positive parts
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.E5Parabolic
open MeasureTheory Filter Topology Set Metric
open Module Real
open scoped ENNReal NNReal RealInnerProductSpace Classical ContDiff

open E5Tests
variable {X : Type*} [MeasurableSpace X] {κ : Measure (X × X)}
    {u v φ ψ : X → ℝ} {A B c e j : ℝ} {G P T : Energy κ}

def gap (e j : ℝ) (u : X → ℝ) (x : X) := j*(u x-e)

def clip (x : ℝ) := min (max x 0) 1

theorem clip_range (x : ℝ) : clip x ∈ Icc (0:ℝ) 1 :=
  ⟨le_min (le_max_right _ _) zero_le_one,min_le_right _ _⟩

theorem clip_zero (hx : c ≤ 0) : clip c = 0 := by simp [clip,max_eq_right hx]

theorem clip_pos (hx : 0 < c) : 0 < clip c := lt_min (hx.trans_le (le_max_left c 0)) one_pos

theorem clip_mono : Monotone clip := fun _ _ h => min_le_min (max_le_max h le_rfl) le_rfl

theorem gap_lift (hu : Lift κ u G) (e j : ℝ) :
    Lift κ (gap e j u) (j • G) := by
  refine ⟨measurable_const.mul (hu.meas.sub measurable_const),?_⟩
  filter_upwards [hu.rep,Lp.coeFn_smul j G] with z he hz
  rw [hz,Pi.smul_apply,smul_eq_mul,he]
  unfold inc gap
  ring

theorem difference_lift (hu : Lift κ u G) (hφ : Lift κ φ P) (c : ℝ) :
    Lift κ (fun x => c*φ x-u x) (c • P-G) := by
  refine ⟨(measurable_const.mul hφ.meas).sub hu.meas,?_⟩
  filter_upwards [hu.rep,hφ.rep,Lp.coeFn_smul c P,Lp.coeFn_sub (c • P) G]
    with z he hp hz hz'
  rw [hz',Pi.sub_apply,hz,Pi.smul_apply,smul_eq_mul,he,hp]
  unfold inc
  ring

theorem local_test (hu : Lift κ u G) (hφ : Lift κ φ P) (hr : ∀ x, φ x ∈ Icc (0:ℝ) 1) :
    ∃ W, Test κ (fun x => φ x * clip (u x)) W := by
  obtain ⟨T,hT,_⟩ := positive_test hu 1
  let v := fun x => φ x * clip (u x)
  have hm : Measurable v := by
    have h₀ := hu.meas
    have h₁ := hφ.meas
    unfold v clip
    fun_prop
  have h : MemLp (inc v) 2 κ := by
    apply ((Lp.memLp P).norm.add (Lp.memLp T).norm).of_le
      ((hm.comp measurable_fst).sub (hm.comp measurable_snd)).aestronglyMeasurable
    filter_upwards [hφ.rep,hT.rep] with z hz hz'
    simp only [Pi.add_apply,Pi.sub_apply,hz,hz',inc,Function.comp_apply,
      positive,Nat.cast_one,one_mul,Real.norm_eq_abs]
    have ht : 0 ≤ |φ z.1 - φ z.2| + |clip (u z.1)-clip (u z.2)| := by positivity
    change |v z.1 - v z.2| ≤ abs (|φ z.1 - φ z.2| + |clip (u z.1)-clip (u z.2)|)
    rw [abs_of_nonneg ht]
    have he : v z.1 - v z.2 =
        (φ z.1 - φ z.2)*clip (u z.1) + φ z.2*(clip (u z.1)-clip (u z.2)) := by
      unfold v
      ring
    rw [he]
    apply (abs_add_le _ _).trans
    rw [abs_mul,abs_mul,abs_of_nonneg (clip_range _).1,abs_of_nonneg (hr _).1]
    exact add_le_add (mul_le_of_le_one_right (abs_nonneg _) (clip_range _).2)
      (mul_le_of_le_one_left (abs_nonneg _) (hr _).2)
  refine ⟨h.toLp _,⟨hm,h.coeFn_toLp⟩,1,fun x => ?_⟩
  rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (hr _).1 (clip_range _).1)]
  exact (mul_le_of_le_one_right (hr _).1 (clip_range _).2).trans (hr _).2

end NonLocalLib.Application.E5Parabolic
