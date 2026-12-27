module

public import NonLocalLib.Application.N16JacobiPolar
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# A common integrable bound in every direction
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.N16.Jacobi
open MeasureTheory Filter Topology Set Metric
open Real
open scoped ENNReal NNReal Classical BigOperators

open scoped Real RealInnerProductSpace
open NonLocalLib.Kernel Module

variable {s t a b c d w p q r R δ ε : ℝ} {i j k m n : ℕ}
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] [Nontrivial E]
variable {x y z u v : E}

local notation "S" => sphere (0 : E) 1
local notation "σ" => Measure.toSphere (volume : Measure E)
variable {f g : E → ℝ} {h : E}

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [Nontrivial E] in
theorem projection_le (x : E) (ω : S) : |⟪x,ω.val⟫| ≤ ‖x‖ := by
  simpa only [mem_sphere_zero_iff_norm.mp ω.property,mul_one] using
    abs_real_inner_le_norm x ω.val

def directional (s p t ε : ℝ) (x : E) (ω : S) :=
  ∫ r in Ioi ε, both s p t ⟪x,ω.val⟫ r

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [Nontrivial E] in
theorem directional_cont (hp : 0 < p) {F : ℝ → ℝ} (hF : Dominates s p t t ‖x‖ F)
    (he : 0 < ε) : Continuous (directional s p t ε x) := by
  have h₁ := Ioi_subset_Ioi he.le
  refine continuous_of_dominated (μ:=volume.restrict (Ioi ε))
    (F:=fun ω : S => both s p t ⟪x,ω.val⟫)
    (fun ω => ((hF.int hp ⟨le_rfl,le_rfl⟩ (projection_le x ω)).mono_set h₁).1)
    (fun ω => (ae_restrict_mem measurableSet_Ioi).mono fun _ hr =>
      hF.2 _ ⟨le_rfl,le_rfl⟩ _ (projection_le x ω) _ (he.trans hr)) (hF.1.mono_set h₁) ?_
  filter_upwards with r
  have hh : Continuous (fun w => both s p t w r) := by
    have h (c : ℝ → ℝ) (hc : Continuous c) :
        Continuous (fun w => ray s p t (c w) r) := by
      have hh : Continuous (fun w => height t (c w) r) := by unfold height;fun_prop
      exact (continuous_const.sub ((posPow_cont hp).comp hh)).mul continuous_const
    exact (h id continuous_id).add (h _ continuous_neg)
  exact hh.comp (continuous_const.inner continuous_subtypeVal)

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [Nontrivial E] in
theorem directional_bound {F : ℝ → ℝ} (hF : Dominates s p t t ‖x‖ F)
    (he : 0 < ε) (ω : S) : ‖directional s p t ε x ω‖ ≤ ∫ r in Ioi 0, F r := by
  have h (r : ℝ) (hr : 0 < r) := hF.2 _ ⟨le_rfl,le_rfl⟩ _ (projection_le x ω) r hr
  have hi : Ioi 0 ∩ Ioi ε = Ioi ε := inter_eq_right.mpr (Ioi_subset_Ioi he.le)
  unfold directional
  conv_lhs => rw [← hi,← setIntegral_indicator measurableSet_Ioi]
  apply norm_integral_le_of_norm_le hF.1
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
  exact (norm_indicator_le_norm_self _ _).trans (h r hr)

end NonLocalLib.Application.N16.Jacobi
