module

public import NonLocalLib.Kernel.DrivenGap
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# The three primitives in the driven comparison

The integrated forcing and the cumulative dissipation are real-valued.
The flux primitive is gradient-valued. We retain pointwise trace
information as well as the almost everywhere derivative formulas.
-/

@[expose] public section
noncomputable section

namespace NonLocalLib.Kernel.RegionField

open MeasureTheory Filter Topology Metric Set
open scoped ENNReal NNReal RealInnerProductSpace Classical

open Function

open NonLocalLib.Kernel ConservedPhase RadialMass

variable {d : ℕ}

open ViscousPhase DissipativePrimitive Trajectory

variable {D : Region d} {K : Ambient d → Ambient d → ℝ} {γ : ℝ → ℝ → Prop}
    {P : Field D → Field D} {τ T L : ℝ} {a b : Run D} {r : Vector D}

def total (a b : Run D) (r : Vector D) (K : Ambient d → Ambient d → ℝ) (τ t : ℝ) :=
  ‖fluxPath a b r t‖^2 + τ * ‖(a.u-b.u) t‖^2 + 2 * accum (interaction K a b) t

theorem Driven.interaction_int (ha : Driven D K γ P τ T a) (hb : Driven D K γ P τ T b) :
    IntegrableOn (RegionField.interaction K a b) (Icc 0 T) := by
  have hi := ha.bond.sub hb.bond
  have hj := ha.state.sub hb.state
  apply (L2.integrable_inner (𝕜 := ℝ) (hi.toLp _) (hj.toLp _)).congr
  filter_upwards [ha.interaction hb,hi.coeFn_toLp,hj.coeFn_toLp] with t h e₁ e₂
  rw [e₁,e₂]
  exact h

theorem Driven.forcing_int (ha : Driven D K γ P τ T a) (hb : Driven D K γ P τ T b) :
    IntegrableOn (forcing a b) (Icc 0 T) := by
  have hi := ha.load.sub hb.load
  exact (memLp_two_iff_integrable_sq_norm hi.aestronglyMeasurable).mp hi

theorem primitive {f : ℝ → ℝ} (hT : 0 ≤ T) (hi : IntegrableOn f (Icc 0 T)) :
    AbsolutelyContinuousOnInterval (accum f) 0 T ∧
    ∀ᵐ t ∂time T, HasDerivAt (accum f) (f t) t :=
  velocity_primitive hT ((intervalIntegrable_iff_integrableOn_Ioc_of_le hT).mpr
    (hi.mono_set Ioc_subset_Icc_self)) (fun _ _ => by rw [initial,zero_add]; rfl)

theorem accum_mono {f : ℝ → ℝ} (hi : IntegrableOn f (Icc 0 T)) (hn : ∀ t, 0 ≤ f t)
    {s t : ℝ} (h₁ : 0 ≤ s) (h₂ : s ≤ t) (h₃ : t ≤ T) : accum f s ≤ accum f t := by
  rw [accum,accum,intervalIntegral.integral_of_le h₁,
    intervalIntegral.integral_of_le (h₁.trans h₂)]
  exact setIntegral_mono_set (hi.mono_set
    (Ioc_subset_Icc_self.trans (Icc_subset_Icc_right h₃)))
    (ae_of_all _ hn) (Eventually.of_forall (Ioc_subset_Ioc_right h₂))

theorem accum_pos {f : ℝ → ℝ} (hn : ∀ t, 0 ≤ f t) {t : ℝ} (ht : 0 ≤ t) :
    0 ≤ accum f t := by
  rw [accum,intervalIntegral.integral_of_le ht]
  exact integral_nonneg hn

theorem Driven.flux_path (ha : Driven D K γ P τ T a) (hb : Driven D K γ P τ T b)
    (hT : 0 ≤ T) (r : Vector D) :
    AbsolutelyContinuousOnInterval (fluxPath a b r) 0 T ∧
    ∀ᵐ t ∂time T, HasDerivAt (fluxPath a b r) ((a.p-b.p) t) t := by
  exact velocity_primitive (a := a.p-b.p) hT
    ((ha.interval hT).sub (hb.interval hT)) fun _ _ => by simp [fluxPath,accum]

theorem Driven.total_derivative (ha : Driven D K γ P τ T a) (hb : Driven D K γ P τ T b)
    (hT : 0 ≤ T) (r : Vector D) :
    AbsolutelyContinuousOnInterval (total a b r K τ) 0 T ∧
    ∀ᵐ t ∂time T, deriv (total a b r K τ) t =
      2 * (⟪fluxPath a b r t,(a.p-b.p) t⟫ + τ * ⟪(a.u-b.u) t,(a.v-b.v) t⟫ +
        RegionField.interaction K a b t) := by
  obtain ⟨h₁,d₁⟩ := ha.flux_path hb hT r
  obtain ⟨h₂,d₂⟩ := primitive hT (ha.interaction_int hb)
  refine ⟨((ac_norm_sq h₁).add ((ac_norm_sq (ha.regular.sub hb.regular)).const_mul τ)).add
    (h₂.const_mul 2),?_⟩
  filter_upwards [d₁,d₂,ha.time_derivative,hb.time_derivative] with t e₁ e₂ h₃ h₄
  have hu : HasDerivAt (a.u-b.u) ((a.v-b.v) t) t := h₃.sub h₄
  rw [show deriv (total a b r K τ) t = _ from
    ((e₁.norm_sq.add (hu.norm_sq.const_mul τ)).add (e₂.const_mul 2)).deriv]
  ring

end NonLocalLib.Kernel.RegionField
