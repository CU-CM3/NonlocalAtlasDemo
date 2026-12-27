module

public import NonLocalLib.Application.F5ChartUniform
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Density away from the origin and a lift of each horizontal point
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.F5.Chart
open MeasureTheory Filter Topology Set Metric
open NonLocalLib.Application.F5Density Blowup Curvature FlatScale Passage
open scoped ENNReal NNReal RealInnerProductSpace Pointwise Classical

variable {n : ℕ} {s α r R a b c d t l ρ δ D M C B : ℝ} {E Ω F : Set (Space n)}
    {e x y z p q w : Space n} {i j : ℕ}
local notation "X" => Space n
local notation "vol" => (volume : Measure (Space n))
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {L : H →ₗᵢ[ℝ] Space n} {u : Space n → ℝ}
variable {y' z' : H} {f : H → ℝ} {A : H → H →L[ℝ] ℝ}

theorem caps_in_ball [NeZero n] (hs : 0 < s) (hs' : s < 1) :
    ∃ b > (0:ℝ), ∀ E : Set X, MeasurableSet E → Minimal s (ball 0 1) E →
      (∃ p ∈ edge E, ‖p‖ < 1/2) → ∀ e d, d < b → slab E e 1 d → CrossesCaps E e 1 d := by
  obtain ⟨c,hc,hd⟩ := density n hs hs'
  obtain ⟨b,hb,h⟩ := strip_small (n:=n) (c:=c*(1/2)^n) (by positivity)
  refine ⟨b,hb,?_⟩
  rintro E he hm ⟨p,hp,hn⟩ e d hh hf
  have hi : ball p (1/2) ⊆ ball (0:X) 1 := by
    intro z hz
    rw [mem_ball] at hz ⊢
    linarith [dist_triangle z p (0:X),dist_zero_right p]
  have h₁ := (hd _ _ he p hp (1/2) (by norm_num)).2 measurableSet_ball hm
  have h₂ (F : Set X) : (vol).real (F ∩ ball p (1/2)) ≤ (vol).real (F ∩ ball 0 1) :=
    ENNReal.toReal_mono (ne_top_of_le_ne_top measure_ball_lt_top.ne
      (measure_mono inter_subset_right)) (measure_mono (inter_subset_inter_right _ hi))
  have h₃ := h e hf.1 _ hh
  exact caps_separate he le_rfl hf
    (h₃.trans_le ((h₁.1 (inter_subset_right.trans hi)).trans (h₂ _)))
    (h₃.trans_le ((h₁.2 (inter_subset_right.trans hi)).trans (h₂ _)))

def point (L : H →ₗᵢ[ℝ] X) (e : X) (y : H) (t : ℝ) := L y + t • e

theorem vertical (hl : Frame e L) (y : H) (t : ℝ) :
    ⟪e,point L e y t⟫ = t := hl.last (y,t)

theorem horizontal (hl : Frame e L) (y : H) (t : ℝ) :
    shadow e (point L e y t) = L y :=
  (unchanged hl.unit (L y) t).trans (shadow_fixed (hl.perp y))

theorem point_diff (y z : H) (a b : ℝ) :
    point L e z b - point L e y a = point L e (z-y) (b-a) := by
  simp only [point,map_sub,sub_smul]
  abel

theorem lift_disk (hl : Frame e L) (hc : CrossesCaps E e 1 d) (hd : d < 1/8) :
    ∃ f : H → ℝ, ∀ y, ‖y‖ < 9/16 →
      point L e y (f y) ∈ edge E ∧ ‖point L e y (f y)‖ < 3/4 := by
  have hh (y : H) : ∃ t, ‖y‖ < 9/16 → point L e y t ∈ edge E ∧ ‖point L e y t‖ < 3/4 := by
    by_cases hy : ‖y‖ < 9/16
    · have hv : |⟪e,L y⟫| + d < (1/8:ℝ)*|⟪e,e⟫| := by
        simpa [hl.perp,real_inner_self_eq_norm_sq,hl.unit] using hd
      obtain ⟨z,hz,he,hn,_⟩ := along hc hl.unit (L y) (by norm_num)
        (by rw [L.norm_map]; linarith) hv
      rw [shadow_fixed (hl.perp y)] at he
      have eq : point L e y ⟪e,z⟫ = z := by
        unfold point
        rw [← he,shadow,sub_add_cancel]
      refine ⟨⟪e,z⟫,fun _ => ?_⟩
      rw [eq]
      rw [L.norm_map] at hn
      exact ⟨hz,by linarith⟩
    exact ⟨0,fun h => (hy h).elim⟩
  exact Classical.axiomOfChoice hh

end NonLocalLib.Application.F5.Chart
