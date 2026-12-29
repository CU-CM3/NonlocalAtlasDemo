module
public import NonLocalLib.Kernel.PhaseCapped
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Control of a cohesive potential by phase field energy
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Kernel.PhaseField
open MeasureTheory Filter Topology Set Metric
open scoped ENNReal NNReal RealInnerProductSpace
open Module NonLocalLib.Kernel.Slicing NonLocalLib.Kernel.SliceLimit
variable {d k : ℕ} {U : Set (Body d)} {q ξ : Body d} {ε : ℝ}
    {u v : Body d → ℝ} {G F : Body d → Body d}

theorem WeakField.probe (H : WeakField u G) (V : WeakField v F)
    (hd : d = k + 1) (hq : ‖q‖ = 1) (he : 0 < ε)
    (hv : ∀ᵐ x ∂volume, v x ∈ Icc (0:ℝ) 1) (U : Set (Body d)) :
    (transverse d).potential U 1 unitWeight capped ε u ≤
      ENNReal.ofReal (diffuseBound v F G ε * omega d) := by
  let L (x ξ : Body d) := ENNReal.ofReal (1 * unitWeight ‖ξ‖ / ε *
    capped ((u (x+ε • ξ) - u x)^2 / (ε*‖ξ‖)))
  have hm : Measurable (Function.uncurry L) := by
    have hs : Measurable (fun p : Body d × Body d => u (p.1+ε • p.2)) :=
      H.meas.comp (continuous_fst.add (continuous_snd.const_smul ε)).measurable
    have h₁ : Measurable (fun _ : Body d × Body d => (1:ℝ) * 1 / ε) := measurable_const
    have h₂ : Measurable (fun _ : Body d × Body d => ε) := measurable_const
    exact (h₁.mul (capped_law.measurable.comp
      (((hs.sub (H.meas.comp measurable_fst)).pow_const 2).div
        (h₂.mul measurable_snd.norm)))).ennreal_ofReal
  let A := ball (0:Body d) 1
  change (∫⁻ x in U, ∫⁻ ξ in A, L x ξ) ≤ _
  rw [lintegral_lintegral_swap hm.aemeasurable]
  have h₁ : (∫⁻ ξ in A, ∫⁻ x in U, L x ξ) ≤
      ∫⁻ _ξ in A, ENNReal.ofReal (diffuseBound v F G ε) := by
    refine lintegral_mono_ae ?_
    filter_upwards [ae_restrict_mem measurableSet_ball] with ξ hξ
    exact H.bound_one_direction V hd hq he hv hξ U
  refine h₁.trans_eq ?_
  rw [lintegral_const,Measure.restrict_apply_univ,← omega_eq (show finrank ℝ (Body d) = d from finrank_euclideanSpace_fin ..),
    Measure.real,ENNReal.ofReal_mul' ENNReal.toReal_nonneg,
    ENNReal.ofReal_toReal measure_ball_lt_top.ne]

#print axioms WeakField.probe

end NonLocalLib.Kernel.PhaseField
