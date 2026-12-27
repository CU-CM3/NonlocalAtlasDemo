module

public import NonLocalLib.Application.E8BoundaryBounded
public import NonLocalLib.Application.E8BoundaryClip
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Convergence of truncations in both terms of the energy
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.E8.Boundary
open MeasureTheory Filter Topology Set Metric
open Real
open scoped ENNReal NNReal Classical BigOperators

open scoped RealInnerProductSpace ContDiff
open C10 (Space)
open NonLocalLib.Kernel

variable {n : ℕ} {s a d r R B t δ ε K L : ℝ} {k m : ℕ}
local notation "X" => Space n

variable {u f g : Space n → ℝ} {x y v c h : Space n} {Ω S : Set (Space n)}

variable {Y : Type*} [MeasurableSpace Y] {μ : Measure Y} {F G : Y → ℝ}

theorem trim_fades (u : X → ℝ) : Fades volume (fun k => u-trim k u) := by
  filter_upwards with x
  obtain ⟨m,hm⟩ := exists_nat_gt |u x|
  filter_upwards [eventually_ge_atTop m] with k hk
  rw [Pi.sub_apply,trim,clip_eq (hm.le.trans (Nat.cast_le.mpr hk)),sub_self]

theorem sq_limit {g : ℕ → Y → ℝ} (hF : MemLp F 2 μ) (hg : ∀ k, MemLp (g k) 2 μ)
    (hf : Fades μ (fun k => F-g k)) (h : ∀ k y, ‖g k y‖ ≤ ‖F y‖) :
    Tendsto (fun k => sq μ (F-g k)) atTop (𝓝 0) := by
  have hi := tendsto_integral_of_dominated_convergence (μ:=μ) (F:=fun k y => (F y-g k y)^2)
    (f:=fun _ => (0:ℝ)) (fun y => 4*F y^2) (fun k => (sq_int (hF.sub (hg k))).1)
    ((sq_int hF).const_mul 4) (by
      intro k
      filter_upwards with y
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      have h' := h k y
      rw [Real.norm_eq_abs,Real.norm_eq_abs] at h'
      have he := sq_le_sq.mpr h'
      linarith [sq_nonneg (F y+g k y)])
    (by
      filter_upwards [hf] with y hy
      apply tendsto_const_nhds.congr'
      filter_upwards [hy] with k hk
      change F y - g k y = 0 at hk
      simp [hk])
  rw [integral_zero] at hi
  exact hi

theorem trim_limit (hu : Whole s u) :
    Tendsto (fun k => energy s (u-trim k u)) atTop (𝓝 0) := by
  have ha := sq_limit hu.field (fun k => (hu.trimmed k).field) (trim_fades u) (trim_le u)
  have hf := pair_fades (trim_fades u) s
  simp only [jump_sub] at hf
  have hb := sq_limit hu.diff (fun k => (hu.trimmed k).diff) hf (jump_trim_le s u)
  simpa only [zero_add,energy,jump_sub] using ha.add hb

end NonLocalLib.Application.E8.Boundary
