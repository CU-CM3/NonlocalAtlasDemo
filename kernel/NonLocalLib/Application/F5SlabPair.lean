module

public import NonLocalLib.Application.F5SlabSlice
public import NonLocalLib.Application.F5SlabCut
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Module

/-!
# F5, a pair of weighted comparison fields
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

theorem weighted_pair (m : Approx b Ω E) (hw : Field Ω W) (hv : Field Ω V)
    (hg : WeightFn g) (hh : ∀ z, g z ∈ Icc (0:ℝ) 1) :
    (∫ z in E, div b (g • W) z + div b (((fun _ : X => (1:ℝ)) - g) • V) z) ≤ m.total := by
  let u : X → ℝ := (fun _ => (1:ℝ)) - g
  have hu : WeightFn u := (weight_const n 1).sub hg
  have h₁ := hw.regular.smul hg.smooth
  have h₂ := hv.regular.smul hu.smooth
  have ht := m.flux_le hg h₁ (fun z => by
    change ‖g z • W z‖ ≤ g z
    rw [norm_smul_of_nonneg (hh z).1]
    exact mul_le_of_le_one_right (hh z).1 (hw.bound z))
  have ht' := m.flux_le hu h₂ (fun z => by
    have hp : 0 ≤ u z := sub_nonneg.mpr (hh z).2
    change ‖u z • V z‖ ≤ u z
    rw [norm_smul_of_nonneg hp]
    exact mul_le_of_le_one_right hp (hv.bound z))
  rw [integral_add (int_div b h₁.smooth h₁.compact).integrableOn
    (int_div b h₂.smooth h₂.compact).integrableOn]
  apply (add_le_add ht ht').trans
  unfold u
  rw [m.area_sub (weight_const n 1) hg,m.area_const]
  linarith

theorem pair_point (b : OrthonormalBasis (Fin n) ℝ X) (hw : Field Ω W) (hv : Field Ω V)
    (hg : ContDiff ℝ 1 g) (z : X) :
    div b (g • W) z + div b (((fun _ : X => (1:ℝ)) - g) • V) z =
      g z * div b W z + (1-g z) * div b V z +
      (fderiv ℝ g z (W z) - fderiv ℝ g z (V z)) := by
  have h := hg.differentiable one_ne_zero z
  rw [div_smul b h (hw.smooth.differentiable one_ne_zero _),
    div_smul b ((differentiableAt_const (1:ℝ)).sub h) (hv.smooth.differentiable one_ne_zero _),
    fderiv_sub (differentiableAt_const (1:ℝ)) h,(hasFDerivAt_const (𝕜:=ℝ) (1:ℝ) z).fderiv]
  change _ + ( (1-g z) * div b V z + ((0:X →L[ℝ] ℝ) (V z) - fderiv ℝ g z (V z))) = _
  rw [show (0:X →L[ℝ] ℝ) (V z) = 0 from rfl]
  ring

end NonLocalLib.Application.F5.ClassicalArea
