module

public import NonLocalLib.Application.F5SlabCharge
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Module

/-!
# F5, localized upper estimate with the sharp planar leading term
-/

@[expose] public section
noncomputable section

namespace NonLocalLib.Application.F5.ClassicalArea
open MeasureTheory Set Filter Topology Metric Module
open scoped RealInnerProductSpace ContDiff Classical

variable {n : ℕ}
local notation "X" => Space n
local notation "vol" => (volume : Measure (Space n))


variable {E F Ω : Set (Space n)} {x y z e v h p : Space n}
  {U V W : Space n → Space n} {f g q : Space n → ℝ}
  {A B C D L P M R r s t a c d ε δ η : ℝ}
  {b : OrthonormalBasis (Fin n) ℝ (Space n)}

theorem derivative_zero (b : OrthonormalBasis (Fin n) ℝ X) (e : X)
    (hf : ContDiff ℝ 1 f) (hc : HasCompactSupport f) :
    (∫ z, fderiv ℝ f z e) = 0 := by
  have hh : (fun z => fderiv ℝ f z e) = div b (fun z => f z • e) :=
    funext fun z => (rank_div b (hf.differentiable one_ne_zero z) e).symm
  rw [hh]
  exact div_zero b (hf.smul contDiff_const) hc.smul_right

theorem upper_int (b : OrthonormalBasis (Fin n) ℝ X)
    (hM : 0 < M) (hb : ∀ t : ℝ, 0 ≤ t → roofSlope t ≤ M)
    (hu : ‖e‖ = 1) (hd : 0 < δ) (hr : 0 < r) (he : MeasurableSet E)
    (ht : TopFree E x e r δ) :
    (∫ z in E, ‖fderiv ℝ (clipped x e r δ) z‖) ≤
      (∫ y, charge x e r δ M y) + ∫ y, outward x (-e) r y := by
  have hf := clipped_smooth x e δ hr
  have hc := clipped_compact x e δ hr
  have h₁ := charge_int x e r δ M
  have h₂ := applied_int hf hc (show Continuous (fun _ : X => e) from continuous_const)
  have h₃ := cost_integrable x (-e) hr
  have hh := integral_mono ((gradient_int hf hc).indicator he)
    (h₁.add (h₂.add h₃)) (clip_point hM hb hu hd hr ht)
  rwa [integral_indicator he,integral_add' h₁ (h₂.add h₃),integral_add' h₂ h₃,
    derivative_zero b e hf hc,zero_add] at hh

theorem Approx.upper_free (m : Approx b Ω E) (he : MeasurableSet E)
    (hM : 0 < M) (hb : ∀ t : ℝ, 0 ≤ t → roofSlope t ≤ M)
    (hu : ‖e‖ = 1) (hd : 0 < δ) (hr : 0 < r)
    (ho : closedBall x r ⊆ Ω) (hf : Flat E x e r δ) (ht : TopFree E x e r δ) :
    m.area (radial x r) ≤ (∫ y, charge x e r δ M y) + ∫ y, outward x (-e) r y := by
  have hc := clipped_smooth x e δ hr
  have hk := clipped_compact x e δ hr
  have h₁ : m.area (radial x r) ≤ m.area (clipped x e r δ) := by
    refine m.mono_edge he (isCompact_closedBall x r) (radial_weight x hr)
      (weight_compact hc hk) (fun z hz => ?_) ?_
    · rw [radial_out hr hz,clipped_out e δ hr hz]
    intro y hy hz
    rw [clipped,marked,screen_top (mul_pos hd hr)
      (by linarith [(abs_le.mp (hf _ hy hz)).1,mul_pos hd hr]),one_mul]
  exact h₁.trans ((m.weighted_bound he hc (fun y => clipped_range _ _ y _ _) hk
    ((supported_ball (fun _ hy => clipped_out e δ hr hy)).trans ho)).trans
      (upper_int b hM hb hu hd hr he ht))

theorem Approx.upper_flat (m : Approx b Ω E) (he : MeasurableSet E)
    (hM : 0 < M) (hb : ∀ t : ℝ, 0 ≤ t → roofSlope t ≤ M)
    (hu : ‖e‖ = 1) (hd : 0 < δ) (hr : 0 < r)
    (ho : closedBall x r ⊆ Ω) (hf : Flat E x e r δ) :
    m.area (radial x r) ≤ (∫ y, charge x e r δ M y) + ∫ y, outward x (-e) r y := by
  rcases top_choice hf with h|h
  · exact m.upper_free he hM hb hu hd hr ho hf h
  rw [← m.area_reverse he (radial_weight x hr)]
  exact (m.reverse he).upper_free he.compl hM hb hu hd hr ho hf.compl h

#print axioms Approx.upper_flat

end NonLocalLib.Application.F5.ClassicalArea
