module

public import NonLocalLib.Application.F5ScaleInitial
public import NonLocalLib.Application.F5ScaleChoice
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Iteration of the normalized alternative at a fixed translated center
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.F5.FlatScale
open MeasureTheory Filter Topology Set Metric
open NonLocalLib.Application.F5Density Blowup Curvature
open scoped ENNReal NNReal RealInnerProductSpace Pointwise Classical

variable {n : ℕ} {s α r R a b c d t l ρ δ : ℝ} {E Ω F : Set (Space n)}
    {e x y z p q : Space n} {i j k m : ℕ}
local notation "X" => Space n
local notation "vol" => (volume : Measure (Space n))
local notation "π₂" => Measure.prod vol vol

variable {L B : ℝ}


theorem Tuning.interval (P : Tuning n s α L δ ρ) : ρ ∈ Ioo (0:ℝ) 1 :=
  ⟨P.pos,by linarith [P.max]⟩

theorem normalized (h : OneSide E x e r (amplitude α k*c) (amplitude α k*b) ρ) :
    Alternative E e α k x r b c ρ := by
  have hp := amp_pos α k
  rcases h with h|h
  · left
    intro z hz ht
    rw [height,div_le_iff₀ hp]
    linarith only [h z hz (by rwa [mul_comm])]
  right
  intro z hz ht
  rw [height,le_div_iff₀ hp]
  linarith only [h z hz (by rwa [mul_comm])]

def Window (E : Set X) (x e : X) (k : ℕ) (α L r b : ℝ) :=
  History (ball 0 (2^k)) E x α L r (amplitude α k*b) ∧ ∃ c, Band E e α k x r b c

def Small (α b r ρ δ : ℝ) (k : ℕ) :=
  amplitude α k*b ≤ ρ*r ∧ amplitude α k*b < δ*r

theorem eventually_small {w : ℕ → ℕ} (hw : Tendsto w atTop atTop)
    (ha : 0 < α) (hr : 0 < r) (hp : 0 < ρ) (hd : 0 < δ) (b : ℝ) :
    ∀ᶠ j in atTop, Small α b r ρ δ (w j) := by
  have h := ((amp_vanish ha).comp hw).mul_const b
  rw [zero_mul] at h
  filter_upwards [h.eventually (gt_mem_nhds (mul_pos hp hr)),
    h.eventually (gt_mem_nhds (mul_pos hd hr))] with j h₁ h₂
  exact ⟨h₁.le,h₂⟩

variable [NeZero n]

theorem Window.step (h : Window E x e k α L r b) (P : Tuning n s α L δ ρ)
    (hs : 0 < s) (hs' : s < 1) (ha : α < s) (hr : 0 < r) (hb : 0 < b)
    (hm : Rescaled E s α k) (hi : ball x r ⊆ ball 0 (2^k)) (hu : ‖e‖=1)
    (hx : x ∈ edge E) (ht : Small α b r ρ δ k) (hf : Band E e α k x r b c) :
    Alternative E e α k x r b c ρ :=
  normalized (translated_step P hs hs' ha measurableSet_ball hm.measurable hm.min
    hi hu hx hr (mul_pos (amp_pos _ _) hb) ht.1 ht.2 h.1 (physical hf))

theorem Window.next (h : Window E x e k α L r b) (P : Tuning n s α L δ ρ)
    (hs : 0 < s) (hs' : s < 1) (ha : 0 < α) (ha' : α < s) (hr : 0 < r) (hb : 0 < b)
    (hm : Rescaled E s α k) (hi : ball x r ⊆ ball 0 (2^k)) (hu : ‖e‖=1)
    (hx : x ∈ edge E) (ht : Small α b r ρ δ k) :
    Window E x e k α L (r*ρ) (b*shrinkage ρ) := by
  obtain ⟨c,hf⟩ := h.2
  refine ⟨?_,band_step P.interval hr hf (h.step P hs hs' ha' hr hb hm hi hu hx ht hf)⟩
  rw [← mul_assoc]
  exact h.1.next ha P.large hr (mul_pos (amp_pos _ _) hb) P.pos (by linarith [P.max])
    hi hu (physical hf)

end NonLocalLib.Application.F5.FlatScale
