module

public import NonLocalLib.Application.F5LimitTouch
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Near-field curvature error controlled by the true quadratic coefficient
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

theorem complemented (s t : ℝ) (F : Set X) (q : X) :
    truncated s t Fᶜ q = -truncated s t F q := by
  have eq (x : X) : Curvature.phase Fᶜ x = -Curvature.phase F x := by
    by_cases hx : x ∈ F <;> simp [Curvature.phase,hx]
  simp only [truncated,eq,neg_mul,integral_neg]

theorem shrink (hr : 0 < r) (ht : 0 < t) (hl : t ≤ r) (hb : 0 < b)
    (hs : b*r ≤ 1/8) (h : Touch E q e r (b*r^2)) :
    Touch E q e t (b*t^2) := by
  have hc : ∀ z : X, ‖z‖ < t/4 → ⟪e,z⟫ < -(2*b)*‖z‖^2 → q+z ∈ E := by
    intro z hz hv
    apply h.curved _ (by linarith)
    rwa [bend_simplify hr]
  refine ⟨h.unit,h.edgePoint,?_,?_⟩
  · intro p hp
    obtain ⟨hm,hn⟩ := in_tangent h.unit ht
      ((mul_le_mul_of_nonneg_left hl hb.le).trans hs) hp
    simpa using hc (p-q) hm hn
  rw [bend_simplify ht]
  exact hc

variable [NeZero n]

theorem inside (hs : 0 < s) (hs' : s < 1) (ho : MeasurableSet Ω) (he : MeasurableSet E)
    (hm : Minimal s Ω E) (hq : Ω ∈ 𝓝 q) (hr : 0 < r) (hb : 0 < b)
    (hl : b*r ≤ 1/8) (h : Touch E q e r (b*r^2)) (ht : 0 < t) (ht' : t ≤ r/4) :
    truncated s t E q ≤ error n s * (2*b) * t^(1-s) := by
  have h₁ : 0 < 4*t := by positivity
  have h₂ : 4*t ≤ r := by linarith
  have ha : 0 < b*(4*t)^2 := by positivity
  have h₃ := shrink hr h₁ h₂ hb hl h
  have hv := h.upper hs hs' ho he hm hq hr
  apply sub_nonpos.mp
  apply upper_limit hv h₁ ha
  intro l hp hd hu
  have hl' : bend (4*t) (b*(4*t)^2)*(4*t) ≤ 1/8 := by
    rw [bend_simplify h₁]
    exact (mul_le_mul_of_nonneg_left h₂ hb.le).trans hl
  have u := mass_gain hs hs' he (D:=∅) MeasurableSet.empty (by simp)
    h₁ ha (ρ:=1/32) le_rfl hl' hp hd hu h₃ (fun _ hu => False.elim hu)
  rw [empty_inter,measureReal_empty,zero_mul,bend_simplify h₁,show 4*t/4=t by ring] at u
  linarith

end NonLocalLib.Application.F5.Passage
