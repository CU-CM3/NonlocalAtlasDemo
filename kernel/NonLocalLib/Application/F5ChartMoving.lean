module

public import NonLocalLib.Application.F5ChartNormal
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Transporting the normal estimates to a moving boundary point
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
variable {N k : ℕ} {v : ℕ → Space n}

theorem edge_translate (p : X) (E : Set X) : edge (recenter p E) = recenter p (edge E) := by
  ext x
  change Boundary x (recenter p E) ↔ Boundary (p+x) E
  have eq (t : ℝ) : ball x t = recenter p (ball (p+x) t) := by
    ext z
    simp [recenter]
  unfold Boundary
  apply forall_congr'
  intro t
  rw [eq]
  change (0 < t → 0 < vol (recenter p (E ∩ ball (p+x) t)) ∧
    0 < vol (recenter p (Eᶜ ∩ ball (p+x) t))) ↔ _
  unfold recenter
  rw [measure_preimage_add,measure_preimage_add]

def zoom (E : Set X) (p : X) := (4:ℝ) • recenter p E

theorem zoom_edge (hx : x ∈ edge E) (p : X) : (4:ℝ) • (x-p) ∈ edge (zoom E p) := by
  rw [zoom,edge_dilate (by norm_num : (0:ℝ)<4),edge_translate]
  apply smul_mem_smul_set
  simpa [recenter] using hx

theorem zoom_min (he : MeasurableSet E) (hm : Minimal s (ball 0 1) E)
    (hp : ‖p‖ < 3/4) : Minimal s (ball 0 1) (zoom E p) := by
  have hi : ball p (1/4) ⊆ ball (0:X) 1 := by
    intro x hx
    rw [mem_ball,dist_zero_right]
    rw [mem_ball] at hx
    linarith [dist_triangle x p (0:X),dist_zero_right x,dist_zero_right p]
  have h := minimal_at p (shrink measurableSet_ball he hm hi)
  rw [recenter_ball] at h
  have h' := dilate_min (by norm_num : (0:ℝ)<4) measurableSet_ball (recenter_meas _ he) h
  rw [dilate_ball (by norm_num : (0:ℝ)<4),smul_zero,show (4:ℝ)*(1/4) = 1 by norm_num] at h'
  exact h'

theorem zoom_slab (hf : slab E e 1 δ) (hx : p ∈ edge E)
    (hp : ‖p‖ < 3/4) (hd : 8*δ ≤ a) : slab (zoom E p) e 1 a := by
  refine ⟨hf.1,fun x he hr => ?_⟩
  rw [zoom,edge_dilate (by norm_num : (0:ℝ)<4),edge_translate] at he
  obtain ⟨z,hz,rfl⟩ := he
  change p+z ∈ edge E at hz
  rw [norm_smul,Real.norm_of_nonneg (by norm_num : (0:ℝ)≤4)] at hr
  have hh := hf.2 _ hz (by linarith [norm_add_le p z])
  rw [inner_add_right] at hh
  have hh' := hf.2 _ hx (by linarith)
  rw [real_inner_smul_right,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<4)]
  have h : |⟪e,z⟫| ≤ 2*δ := by
    rw [abs_le] at *
    constructor <;> linarith
  linarith

end NonLocalLib.Application.F5.Chart
