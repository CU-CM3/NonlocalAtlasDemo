module

public import NonLocalLib.Application.F5PlaneIntegral
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Comparing two truncations using an upper contact
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.F5.Planar
open MeasureTheory Filter Topology Set Metric
open scoped ENNReal NNReal RealInnerProductSpace Pointwise Classical

variable {H : Type*} [NormedAddCommGroup H]
    {s α b r t R C A : ℝ} {x y z h v : H} {f g : H → ℝ}

theorem second_add (f g : H → ℝ) (x z : H) :
    second (f+g) x z = second f x z + second g x z := by
  simp only [second,Pi.add_apply]
  ring

theorem second_neg (f : H → ℝ) (x z : H) :
    second (-f) x z = -second f x z := by
  simp only [second,Pi.neg_apply]
  ring

theorem second_shift (f : H → ℝ) (x y z : H) :
    second (fun w => f (x+w)) y z = second f (x+y) z := by
  simp [second,add_assoc,add_sub_assoc]

variable [InnerProductSpace ℝ H] [FiniteDimensional ℝ H] [MeasurableSpace H] [BorelSpace H]
    [Nontrivial H]
local notation "vol" => (volume : Measure H)

theorem tail_add (hs : 0 < s) (hs' : s < 1) (ha : 0 ≤ α) (ha' : α < s)
    (hf : Continuous f) (pf : Grows α f) (hg : Continuous g) (pg : Grows α g)
    (ht : 0 < t) (x : H) : tail s t (f+g) x = tail s t f x + tail s t g x := by
  simp only [tail,second_add,add_mul]
  rw [integral_add (int_second hs hs' ha ha' hf pf ht x) (int_second hs hs' ha ha' hg pg ht x)]

omit [Nontrivial H] in
theorem tail_neg (s t : ℝ) (f : H → ℝ) (x : H) : tail s t (-f) x = -tail s t f x := by
  simp only [tail,second_neg,neg_mul,integral_neg]

omit [Nontrivial H] in
theorem tail_shift (s t : ℝ) (f : H → ℝ) (x y : H) :
    tail s t (fun w => f (x+w)) y = tail s t f (x+y) := by
  simp only [tail,second_shift]

theorem compare (hs : 0 < s) (hs' : s < 1) (ha : 0 ≤ α) (ha' : α < s)
    (hf : Continuous f) (pf : Grows α f) (ht : 0 < t) (htr : t ≤ r)
    (hA : 0 ≤ A) (h : ∀ z, ‖z‖ < r → second f x z ≤ A*‖z‖^2) :
    tail s t f x ≤ tail s r f x + A*(r^(1-s)*charge H s) := by
  have hr := ht.trans_le htr
  rw [← integral_cost hr,← integral_const_mul,tail,tail,
    ← integral_add (int_second hs hs' ha ha' hf pf hr x) ((local_int hs' hr).const_mul A)]
  apply integral_mono (int_second hs hs' ha ha' hf pf ht x)
    ((int_second hs hs' ha ha' hf pf hr x).add ((local_int hs' hr).const_mul A))
  intro z
  simp only [Pi.add_apply,localCost]
  by_cases hz : ‖z‖ < r
  · rw [ite_eq_left hz]
    have hz' : weight s r z = 0 := by simp [weight,not_le.mpr hz]
    rw [hz',mul_zero,zero_add,← mul_assoc]
    exact mul_le_mul (h z hz) (weight_le _ _ _) (weight_nonneg _ _ _) (by positivity)
  simp [weight,hz,le_of_not_gt hz,htr.trans (le_of_not_gt hz)]

end NonLocalLib.Application.F5.Planar
