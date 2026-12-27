module

public import NonLocalLib.Application.F5LimitOrientation
public import NonLocalLib.Application.F5LimitSlice
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# A fixed bounded envelope for every sliced annulus
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.F5.Passage
open MeasureTheory Filter Topology Set Metric
open NonLocalLib.Application.F5Density Blowup Curvature FlatScale
open scoped ENNReal NNReal RealInnerProductSpace Pointwise Classical

variable {n : ℕ} {s α r R a b c d t l ρ δ D M C B : ℝ} {E Ω F : Set (Space n)}
    {e x y z p q w : Space n} {i j : ℕ}
local notation "X" => Space n
local notation "vol" => (volume : Measure (Space n))
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {L : H →ₗᵢ[ℝ] Space n} {u : Space n → ℝ}

theorem Oriented.height_bound (h : Oriented E F w s D d j) (hq : q ∈ edge E)
    (hd : ‖q‖ < D) : |⟪w,q⟫| ≤ d := by
  rw [h.same] at hq
  obtain ⟨hp,hn⟩ := on_edge hq
  rw [← dist_zero_right] at hd
  exact abs_le.mpr ⟨by simpa using h.side.1 _ hn hd,by simpa using h.side.2 _ hp hd⟩

theorem Oriented.pair_zero (h : Oriented E F w s D d j)
    (hd : ‖q‖+‖z‖ < D) (hq : |⟪w,q⟫| ≤ d) (hz : 2*d < |⟪w,z⟫|) :
    FlatScale.symm F q z = 0 := by
  have ht (y : X) (hy : ‖y‖ = ‖z‖) :
      (d < ⟪w,q+y⟫ → q+y ∉ F) ∧ (⟪w,q+y⟫ < -d → q+y ∈ F) := by
    have hb : dist (q+y) 0 < D := by
      rw [dist_zero_right]
      exact (norm_add_le _ _).trans_lt (by rwa [hy])
    refine ⟨fun hm hp => ?_,fun hm => Classical.byContradiction fun hp => ?_⟩
    · linarith [h.side.2 _ (h.clean.1 hp) hb]
    linarith [h.side.1 _ (h.clean.2 hp) hb]
  have p := ht z rfl
  have m := ht (-z) (norm_neg _)
  simp only [inner_add_right,inner_neg_right] at p m
  rw [abs_le] at hq
  rcases lt_abs.mp hz with a|a
  · simp [FlatScale.symm,signAt,Curvature.phase,p.1 (by linarith),m.2 (by linarith)]
  simp [FlatScale.symm,signAt,Curvature.phase,p.2 (by linarith),m.1 (by linarith)]

theorem pair_bound (hs : 0 < s) (ht : 0 < t) (hr : t ≤ R) (F : Set X) (q z : X) :
    ‖FlatScale.symm F q z * shell s t R z‖ ≤ 2*t^Curvature.power n s := by
  rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (shell_nn _ hr _)]
  refine mul_le_mul ?_ ?_ (shell_nn _ hr _) (by norm_num)
  · apply (abs_add_le _ _).trans
    simp [signAt,phase_abs]
    norm_num
  exact (sub_le_self _ (cut_nonneg _ _ _)).trans (cut_le hs ht _)

theorem Oriented.box (h : Oriented E F w s D (C*a) j)
    (hr : Frame e L) (hw : 0 < ⟪w,e⟫) (ha : 0 < a) (hq : q ∈ edge E)
    (hd : ‖q‖+R < D) (hs : 0 < s) (ht : 0 < t) (hu : t < R)
    (y : H) (l : ℝ) :
    ‖samplePair L e w a s t R F q y l‖ ≤ 2*t^Curvature.power n s ∧
    (R ≤ ‖y‖ → samplePair L e w a s t R F q y l = 0) ∧
    (2*C < |l| → samplePair L e w a s t R F q y l = 0) := by
  let z := probe L e w a y l
  have out (hz : R ≤ ‖z‖) : samplePair L e w a s t R F q y l = 0 :=
    mul_eq_zero_of_right _ (shell_out _ hu.le z hz)
  refine ⟨pair_bound hs ht hu.le _ _ _,fun hy => out (hy.trans (hr.shorter _ _ _ _)),?_⟩
  intro hl
  rcases le_or_gt R ‖z‖ with hz|hz
  · exact out hz
  apply mul_eq_zero_of_left
  apply h.pair_zero (z:=z) (by linarith) (h.height_bound hq (by linarith))
  unfold z
  rw [probe_inner hw,abs_mul,abs_of_pos ha]
  linarith [mul_lt_mul_of_pos_left hl ha]

end NonLocalLib.Application.F5.Passage
