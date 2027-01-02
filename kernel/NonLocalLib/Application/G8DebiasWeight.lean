module

public import NonLocalLib.Application.G7ConsistencyEvent
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# G8 · Removing the sampling density on complete kernel balls
-/

@[expose] public section
noncomputable section

namespace NonLocalLib.Application.G8.Debias

open MeasureTheory Filter Topology Metric Set
open scoped ENNReal NNReal RealInnerProductSpace Classical

open NonLocalLib.Application.G7Moments NonLocalLib.Application.G7Taylor
open NonLocalLib.Application.G7Radial

variable {d : ℕ} {f : Vec d → ℝ} {b B h δ : ℝ} {S : Set (Vec d)} {η : ℝ → ℝ}

def law (f : Vec d → ℝ) := volume.withDensity (fun y => ENNReal.ofReal (f y))

structure Patch (f : Vec d → ℝ) (S : Set (Vec d)) (b h : ℝ) : Prop where
  meas : Measurable f
  centers : MeasurableSet S
  pos : 0 < b
  lower : ∀ x ∈ S, ∀ y, dist y x < 2*h → b ≤ f y

def delta (h : ℝ) (x y : Vec d) := h⁻¹ • (y-x)

def importance (η : ℝ → ℝ) (h : ℝ) (f : Vec d → ℝ) (S : Set (Vec d))
    (x y : Vec d) : ℝ := if x ∈ S then η ‖delta h x y‖ / f y else 0

theorem norm_delta (hh : 0 < h) (x y : Vec d) :
    ‖delta h x y‖ = dist y x/h := by
  rw [delta,norm_smul,Real.norm_of_nonneg (by positivity),dist_eq_norm,div_eq_inv_mul]

theorem active (H : Patch f S b h) (hh : 0 < h) (R : Radial η B)
    {x y : Vec d} (hx : x ∈ S) (ha : η ‖delta h x y‖ ≠ 0) :
    ‖delta h x y‖ < 2 ∧ b ≤ f y := by
  have ht : ‖delta h x y‖ < 2 := lt_of_not_ge (fun hc => ha (R.cutoff _ hc))
  refine ⟨ht,H.lower x hx y ?_⟩
  rwa [norm_delta hh,div_lt_iff₀ hh] at ht

theorem importance_bound (H : Patch f S b h) (hh : 0 < h) (R : Radial η B)
    (x y : Vec d) : importance η h f S x y ∈ Icc 0 (B/b) := by
  have hb := H.pos
  have hB := R.pos
  unfold importance
  split
  · rename_i hx
    by_cases hz : η ‖delta h x y‖ = 0
    · rw [hz,zero_div]; exact ⟨le_rfl,by positivity⟩
    have hp := (active H hh R hx hz).2
    have hv := R.bound _ (norm_nonneg (delta h x y))
    exact ⟨div_nonneg hv.1 (hb.le.trans hp),(div_le_div_of_nonneg_right hv.2 (hb.le.trans hp)).trans
      (div_le_div_of_nonneg_left hB.le hb hp)⟩
  exact ⟨le_rfl,by positivity⟩

theorem measurable_importance (H : Patch f S b h) (R : Radial η B) :
    Measurable (Function.uncurry (importance η h f S)) := by
  unfold Function.uncurry importance
  exact Measurable.ite (H.centers.preimage measurable_fst)
    ((R.meas.comp (by unfold delta; fun_prop)).div (H.meas.comp measurable_snd)) measurable_const

end NonLocalLib.Application.G8.Debias
