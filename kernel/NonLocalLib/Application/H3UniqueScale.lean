module

public import NonLocalLib.Application.H3Probe
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-!
# H3 · An exact normalization test for (5.4)

A single test at Laplace argument one determines the generator
coefficient. Its source value is zero while its resolvent value is
positive. No Fourier separation or formal inversion is needed.
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.H3.Resolvent

open MeasureTheory Set Filter Topology
open scoped RealInnerProductSpace ENNReal
open NonLocalLib.Kernel NonLocalLib.Application.H3Fifth Kinetic
open Real Function ProbabilityTheory ShiftResolvent

variable {Ω W E : Type*} [MeasurableSpace Ω] [MeasurableSpace W]
    {P : Measure Ω} {Q : Measure W} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    {A : Ω → ℝ → E} {U : W → ℝ → ℝ} {μ : Measure E} {p : ℝ → E → ℝ}
    {φ : E → ℂ} {g : ℝ → ℝ} {β κ s t r a : ℝ}

variable [SFinite μ] [μ.IsAddRightInvariant] [NullSingletonClass μ]

theorem probe_value (m : Increments P A) (d : Densities μ p) (hd : Marginals P A μ p)
    (hg : Stable g β κ) : residual μ p (density g β p) probe β 1 ≠ 0 := by
  let f := density g β p
  let H (t : ℝ) := exp (-1*t) * ∫ x, f t x * min ‖x‖ 1 ∂μ
  have he : (fun t => (exp (-1*t):ℂ)*acted μ p f probe 0 t) =
      (fun t => (H t:ℂ)) := by
    funext t
    rw [acted,paired,ite_eq_left rfl,probe_integral]
    simp only [H,Complex.ofReal_mul]
  have hi := (transformed m d hd probe_test hg one_pos le_rfl).1
  change Integrable (fun t => (exp (-1*t):ℂ)*acted μ p f probe 0 t) ray at hi
  rw [he] at hi
  have hI : Integrable H ray := by
    apply hi.re.congr
    exact Eventually.of_forall fun _ => Complex.ofReal_re _
  have hp : ∀ᵐ t ∂ray, 0 < H t := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    obtain ⟨h₁,h₂,h₃⟩ := hg.density_mass ht d
    exact mul_pos (exp_pos _) (probe_positive h₁ h₂ h₃)
  have hn : (∫ t in Ioi (0:ℝ), H t) ≠ 0 := by
    have hr : ray univ ≠ 0 := by simp [ray,Real.volume_Ioi]
    have : NeZero ray := ⟨fun e => hr (by rw [e]; rfl)⟩
    intro e
    have h₀ := (integral_eq_zero_iff_of_nonneg_ae (hp.mono fun _ hv => hv.le) hI).mp e
    obtain ⟨t,ht,ht'⟩ := (hp.and h₀).exists
    exact ht.ne' ht'
  have hs : laplace 1 (injection β (probe (E := E))) = 0 := by
    rw [(source hg.below one_pos probe).2]
    simp [probe]
  rw [residual,Real.one_rpow,Complex.ofReal_one,one_mul,hs,sub_zero,transform,laplace,he,
    integral_complex_ofReal]
  exact Complex.ofReal_ne_zero.mpr hn

theorem coefficient (m : Increments P A) (d : Densities μ p) (hd : Marginals P A μ p)
    (hg : Stable g β κ) (c : ℝ) :
    Equation μ p (density g β p) β c ↔ c = κ⁻¹ := by
  refine ⟨fun h => ?_,fun he => he.symm ▸ kinetic m d hd hg⟩
  obtain ⟨L,hL,he⟩ := (h _ probe_test 1 one_pos).2.2
  have hv := variation m d hd probe_test hg one_pos
  have hl := (hL.derivWithin (uniqueDiffWithinAt_Ici _)).symm.trans
    (hv.derivWithin (uniqueDiffWithinAt_Ici _))
  rw [hl,← mul_assoc] at he
  have eq := mul_right_cancel₀ (probe_value m d hd hg) ((one_mul _).trans he)
  have hc : 1 = c * κ := by exact_mod_cast eq
  exact (eq_inv_of_mul_eq_one_left hc.symm)

#print axioms coefficient

end NonLocalLib.Application.H3.Resolvent
