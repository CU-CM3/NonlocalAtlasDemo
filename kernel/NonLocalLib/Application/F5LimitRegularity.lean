module

public import NonLocalLib.Application.F5LimitEquation
public import NonLocalLib.Application.F5LimitDerivative
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Every limiting graph of the minimizing sets is linear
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
variable {u : Space n → ℝ}
variable {A : ℕ → Set (Space n)} {v : ℕ → Space n} {k : ℕ → ℕ}

variable [NeZero n]

theorem Family.linear (h : Family s α A v k e u) (he : ‖e‖=1)
    (h₀ : u 0 = 0) (hu : ∀ z, u z = u (Blowup.shadow e z)) :
    ∃ w : X, ∀ z, u z = ⟪w,z⟫ := by
  let L := (plane e).subtypeₗᵢ
  have m : Frame e L := canonical he
  apply pull_linear m hu
  have hz : (u ∘ L) 0 = 0 := by simp [h₀]
  cases subsingleton_or_nontrivial (plane e) with
  | inl htr => exact ⟨0,fun y => by rw [Subsingleton.elim y 0,hz,inner_zero_right]⟩
  | inr htr =>
    exact Planar.liouville h.positive h.below h.exp_pos.le h.exp_lt (h.equation m hu) hz

theorem regularity (hs : 0 < s) (hs' : s < 1) (ha : 0 < α) (ha' : α < s) :
    RegularityInput n s α := by
  intro A k v hk hm hv e u hp
  have h : Family s α A v k e u :=
    ⟨hs,hs',ha,ha',hk,hm,hv,hp.axes,hp.continuous,hp.polynomial,hp.near⟩
  obtain ⟨w,hw⟩ := h.linear hp.unit hp.zero hp.horizontal
  exact linear_estimate α w hw

#print axioms regularity

end NonLocalLib.Application.F5.Passage
