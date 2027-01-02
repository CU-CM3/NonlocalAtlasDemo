module

public import NonLocalLib.Application.G8DebiasStatement
public import NonLocalLib.Application.G8RimDisk
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# G8 · A cap near the right edge and an inward disk
-/

@[expose] public section
noncomputable section

namespace NonLocalLib.Application.G8.Rim

open MeasureTheory Filter Topology Metric Set
open scoped ENNReal NNReal RealInnerProductSpace Classical

open NonLocalLib.Application.G7Moments NonLocalLib.Application.G7Taylor
open NonLocalLib.Application.G7Radial

def spot (r : ℝ) := ball (along (1-2*r)) r

def radius (h : ℝ) := h^2/512

def cap (h : ℝ) := spot (radius h)

def inward (h : ℝ) := ball (along (1-h/2)) (h/8)

variable {r h : ℝ} {x : Plane}

theorem center_gap (r : ℝ) : dist axis (along (1-r)) = |r| := by
  have hu : along 1 = axis := one_smul _ _
  simpa only [hu,sub_sub_cancel] using separation 1 (1-r)

theorem coord_gap (x : Plane) (r : ℝ) : |x 0-r| ≤ dist x (along r) := by
  have he : along r 0 = r := by simp [along,axis,e,EuclideanSpace.single]
  have hb := PiLp.norm_apply_le (x-along r) 0
  rw [PiLp.sub_apply,he,Real.norm_eq_abs,← dist_eq_norm] at hb
  exact hb

theorem subset {s : ℝ} (hs : s ≤ 1) (hr : r ≤ s) :
    ball (along (1-s)) r ⊆ Ω := by
  intro y hy
  rw [mem_ball] at hy
  have he := dist_triangle y (along (1-s)) 0
  have hc : dist (along (1-s)) 0 = 1-s := by
    rw [dist_zero_right,along,norm_smul,unit,mul_one,Real.norm_of_nonneg (by linarith)]
  rw [hc] at he
  exact mem_ball.mpr (by linarith)

theorem radii (hh : 0 < h) (ht : h ≤ 1) :
    0 < radius h ∧ 2*radius h ≤ 1 ∧ radius h ≤ h/8 := by
  unfold radius
  exact ⟨by positivity,by nlinarith,by nlinarith⟩

theorem cap_mass (hh : 0 < h) (ht : h ≤ 1) : μ.real (cap h) = (radius h)^2 :=
  mass (radii hh ht).1 (subset (radii hh ht).2.1 (by linarith [(radii hh ht).1]))

theorem inward_mass (hh : 0 < h) (ht : h ≤ 1) : μ.real (inward h) = (h/8)^2 :=
  mass (by positivity) (subset (by linarith) (by linarith))

theorem cap_coord (hx : x ∈ cap h) : 1-3*radius h < x 0 := by
  have he : dist x (along (1-2*radius h)) < radius h := mem_ball.mp hx
  linarith [(abs_le.mp (coord_gap x (1-2*radius h))).1]

theorem extreme (hh : 0 < h) (hx : x ∈ Ω) (he : 1-3*radius h < x 0) :
    dist x axis ≤ h/8 := by
  have ht : ‖x‖ < 1 := by simpa [Ω] using hx
  have hc : ⟪x,axis⟫ = x 0 := by rw [real_inner_comm]; simp [axis,e,EuclideanSpace.inner_single_left]
  rw [dist_eq_norm]
  apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
  rw [norm_sub_sq_real,hc,unit]
  unfold radius at he
  nlinarith [norm_nonneg x]

end NonLocalLib.Application.G8.Rim
