module

public import NonLocalLib.Application.F5SlabCalibration
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Module

/-!
# F5, area lower bound from opposite phases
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

theorem Approx.calibration (m : Approx b Ω E) (he : MeasurableSet E)
    (hM : 0 < M) (hb : ∀ t : ℝ, 0 ≤ t → roofSlope t ≤ M)
    (hu : ‖e‖ = 1) (hr : 0 < r) (ho : closedBall x r ⊆ Ω)
    (ht : TopFree E x e r δ) (hl : LowFull E x e r δ) :
    (∫ y, outward x e r y) ≤ m.area (radial x r) + ∫ y, charge x e r δ M y := by
  have hf := (radial_weight x hr).smooth
  have hc := radial_compact x hr
  have hi := applied_int hf hc (show Continuous (fun _ : X => e) from continuous_const)
  have hj := charge_int x e r δ M
  have hh := integral_mono (cost_integrable x e hr) ((hi.indicator he).add hj)
    (calibration_point hM hb hu hr ht hl)
  rw [integral_add' (hi.indicator he) hj,integral_indicator he] at hh
  let V (z : X) := radial x r z • e
  have hv : Regular Ω V :=
    ⟨hf.smul contDiff_const,hc.smul_right,
      (tsupport_smul_subset_left (radial x r) (fun _ => e)).trans
        ((supported_ball (fun _ hy => radial_out hr hy)).trans ho)⟩
  have hm := m.flux_le (radial_weight x hr) hv (fun z => by
    unfold V
    rw [norm_smul_of_nonneg (radial_nn _ _ _),hu,mul_one])
  have hd' : div b V = fun z => fderiv ℝ (radial x r) z e :=
    funext fun z => rank_div b (hf.differentiable one_ne_zero _) e
  rw [flux,hd'] at hm
  exact hh.trans (add_le_add hm le_rfl)

theorem low_of_mass (hf : Flat E x e r δ) (ht : TopFree E x e r δ)
    (hm : volume.real (belt x e r δ) < diskMass E x r) : LowFull E x e r δ := by
  rcases top_choice hf.neg with h|h
  · have hs : E ∩ closedBall x r ⊆ belt x e r δ := by
      intro y hy
      have h₁ : height x e y ≤ δ*r := le_of_not_gt fun hz => ht _ hy.2 hz hy.1
      have h₂ : height x (-e) y ≤ δ*r := le_of_not_gt fun hz => h _ hy.2 hz hy.1
      rw [height,inner_neg_left] at h₂
      change -height x e y ≤ δ*r at h₂
      exact ⟨hy.2,show |height x e y| ≤ δ*r from abs_le.mpr ⟨by linarith,h₁⟩⟩
    exact False.elim ((not_le.mpr hm) (measureReal_mono hs (belt_fin _ _ _ _)))
  intro y hy hz
  apply Classical.byContradiction
  intro h'
  have heq : height x (-e) y = -height x e y := by rw [height,inner_neg_left,height]
  exact h y hy (by linarith) h'

#print axioms Approx.calibration

end NonLocalLib.Application.F5.ClassicalArea
