module

public import NonLocalLib.Application.F5LimitRise
public import NonLocalLib.Application.F5LimitPeak
public import NonLocalLib.Application.F5LimitLocalization
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# A maximum on the boundary controls the whole lower phase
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

theorem Oriented.support (h : Oriented E F e s D d j) (hB : 0 < B)
    (hp : Best E e α j x w B r q) (hr : 0 < r) (hd : ‖x‖+r < D)
    (hs : d < r/16) (hm : amplitude α j * (‖w‖+4*B*r) < 1)
    (hx : dist q x < r/8) (hz : ‖z‖ < r/4) (hf : q+z ∈ F) :
    adjusted (height e α j) x w B (q+z) ≤ adjusted (height e α j) x w B q := by
  have hy := inside_move hx hz
  have hD : ‖q+z‖ + r/2 < D := by linarith [norm_sub_norm_le (q+z) x]
  have hqD : ‖q‖ < D := by
    rw [dist_eq_norm] at hx
    linarith [norm_sub_norm_le q x]
  have hu := (abs_le.mp (h.height_bound hp.1.1 hqD)).1
  have hz' : -‖z‖ ≤ ⟪e,z⟫ := (abs_le.mp (by
    simpa only [Real.norm_eq_abs,h.unit,one_mul] using norm_inner_le_norm e z (𝕜:=ℝ) :
      |⟪e,z⟫| ≤ ‖z‖)).1
  have hx' : d < ⟪e,q+z⟫+r/2 := by rw [inner_add_right]; linarith
  obtain ⟨b,hb,hp'⟩ := along h.measurable h.unit h.side (h.clean.1 hf) (half_pos hr) hD hx'
  rw [← h.same] at hp'
  have hball := (vertical_move hy h.unit hb).1
  apply (rises hy h.unit hb hB hm).trans
  exact hp.2 _ ⟨hp',by rwa [mem_closedBall,dist_eq_norm]⟩

end NonLocalLib.Application.F5.Passage
