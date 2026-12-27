module

public import NonLocalLib.Application.F5ScaleSlide
public import NonLocalLib.Application.F5ScaleReflection
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# A genuine interior ball and the sharper quadratic bound at contact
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


structure Touch (E : Set X) (q u : X) (r d : ℝ) : Prop where
  unit : ‖u‖=1
  edgePoint : q ∈ edge E
  inner : ball (q-(r/8) • u) (r/8) ⊆ E
  curved : ∀ z : X, ‖z‖ < r/4 → ⟪u,z⟫ < -(2*bend r d)*‖z‖^2 → q+z ∈ E

theorem tangent_edge (hc : Clean E) (hq : q ∈ Blowup.phase Eᶜ) (hu : ‖e‖=1)
    (hr : 0 < r) (hb : ball (q-r • e) r ⊆ E) : q ∈ edge E := by
  apply phase_edge E
  refine ⟨?_,hq⟩
  have h : closure (ball (q-r • e) r) ⊆ Blowup.phase E :=
    closure_minimal (hb.trans hc.1) Measure.isClosed_support
  apply h
  rw [closure_ball _ hr.ne',mem_closedBall,dist_eq_norm,sub_sub_cancel,
    norm_smul,Real.norm_of_nonneg hr.le,hu,mul_one]

theorem touching (hc : Clean E) (hu : ‖e‖=1) (hr : 0 < r) (hd : 0 < d)
    (ha : bend r d*r ≤ 1/8) (hq : q ∈ Blowup.phase Eᶜ) (hx : dist q x ≤ r/8)
    (hm : IsMinOn (test x e (bend r d)) (closedBall x (r/2) ∩ Blowup.phase Eᶜ) q) :
    ∃ u, Touch E q u r d := by
  obtain ⟨u,h₀,h₁⟩ := normalize_axis hu (bend_pos hr hd) ha hx
  have hh (z : X) (hz : ‖z‖ < r/4) (hl : ⟪u,z⟫ < -(2*bend r d)*‖z‖^2) :
      q+z ∈ E := by
    by_contra he
    apply (h₁ z hl).not_ge
    apply hm
    refine ⟨mem_closedBall.mpr ?_,hc.2 he⟩
    have eq : dist (q+z) q = ‖z‖ := by simp [dist_eq_norm]
    linarith [dist_triangle (q+z) q x]
  have hb : ball (q-(r/8) • u) (r/8) ⊆ E := by
    intro y hy
    obtain ⟨h₂,h₃⟩ := in_tangent h₀ hr ha hy
    simpa using hh (y-q) h₂ h₃
  exact ⟨u,h₀,tangent_edge hc hq h₀ (by positivity) hb,hb,hh⟩

theorem Touch.upper [NeZero n] {u : X} (h : Touch E q u r d)
    (hs : 0 < s) (hs' : s < 1) (ho : MeasurableSet Ω) (he : MeasurableSet E)
    (hm : Minimal s Ω E) (hΩ : Ω ∈ 𝓝 q) (hr : 0 < r) : UpperAt s E q :=
  tangent_contact hs hs' ho he hm hΩ h.edgePoint h.unit (by positivity) h.inner

theorem Touch.outside {u : X} (h : Touch E q u r d)
    (hz : ‖z‖ < r/4) (ht : (2*bend r d)*‖z‖^2 < |⟪u,z⟫|) : 0 ≤ symm E q z := by
  rcases lt_abs.mp ht with a|a
  · rw [← symm_neg]
    apply symm_hit (h.curved _ (by simpa) _)
    rw [inner_neg_right,norm_neg]
    linarith
  exact symm_hit (h.curved _ hz (by linarith))

end NonLocalLib.Application.F5.FlatScale
