module

public import NonLocalLib.Application.F5LimitFrame
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# From a phase point to the nearby boundary along the slab axis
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

theorem closed_edge (E : Set X) : IsClosed (edge E) := by
  have eq : edge E = Blowup.phase E ∩ Blowup.phase Eᶜ :=
    Subset.antisymm (fun _ h => on_edge h) (phase_edge E)
  rw [eq]
  exact Measure.isClosed_support.inter Measure.isClosed_support

theorem along (he : MeasurableSet E) (hu : ‖w‖ = 1) (hl : Below E 0 w D 0 d)
    (hp : p ∈ Blowup.phase E) (hr : 0 < r) (hv : ‖p‖+r < D)
    (hd : d < ⟪w,p⟫+r) :
    ∃ b ∈ Icc (0:ℝ) r, p+b • w ∈ edge E := by
  let f : ℝ → X := fun b => p+b • w
  have hr' : f r ∈ Blowup.phase Eᶜ := by
    have hq : f r ∈ Blowup.phase E ∪ Blowup.phase Eᶜ := by rw [phases_cover he]; trivial
    apply hq.resolve_left
    intro h
    have h' : dist (f r) 0 < D := by
      rw [dist_zero_right]
      apply (norm_add_le _ _).trans_lt
      rwa [norm_smul,Real.norm_of_nonneg hr.le,hu,mul_one]
    have hh := hl.2 _ h h'
    unfold f at hh
    rw [inner_add_right,real_inner_smul_right,real_inner_self_eq_norm_sq,hu] at hh
    linarith
  have conn := (isPreconnected_Icc (a:=(0:ℝ)) (b:=r)).image f
    (show Continuous f by unfold f; fun_prop).continuousOn
  obtain ⟨_,⟨b,hb,rfl⟩,hz⟩ := crosses he conn
    ⟨p,⟨0,left_mem_Icc.mpr hr.le,by simp [f]⟩,hp⟩
    ⟨_,⟨r,right_mem_Icc.mpr hr.le,rfl⟩,hr'⟩
  exact ⟨b,hb,hz⟩

theorem along_height (hu : ‖w‖ = 1) (p : X) (b α : ℝ) (k : ℕ) :
    height w α k (p+b • w) = height w α k p + b / amplitude α k := by
  rw [height,height,inner_add_right,real_inner_smul_right,real_inner_self_eq_norm_sq,hu]
  ring

theorem along_shadow (hu : ‖w‖ = 1) (p : X) (b : ℝ) :
    shadow w (p+b • w) = shadow w p := by
  rw [shadow,shadow,inner_add_right,real_inner_smul_right,real_inner_self_eq_norm_sq,hu,
    one_pow,mul_one,add_smul]
  abel

end NonLocalLib.Application.F5.Passage
