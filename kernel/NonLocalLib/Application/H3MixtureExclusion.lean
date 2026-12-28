module

public import NonLocalLib.Application.H3MixtureSymbol
public import Mathlib.Analysis.Normed.Module.HahnBanach
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-!
# H3 · Random time laws excluded by an inverse moment

For a full operator-scaled Lévy motion, stability of an independent
positive time mixture forces a finite negative first moment of that
time. This applies in every nonzero finite real dimension.
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.H3.Projection

open MeasureTheory Set Filter Topology
open scoped RealInnerProductSpace ENNReal
open NonLocalLib.Kernel NonLocalLib.Application.H3Fifth
open Kinetic Orbit ProbabilityTheory
open MixtureOrbit

variable {Ω W E : Type*} [MeasurableSpace Ω] [MeasurableSpace W]
    {P : Measure Ω} {Q : Measure W} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
    {A : Ω → ℝ → E} {U : W → ℝ → ℝ} {β t : ℝ}

variable {Y : W → ℝ} {z : ℂ}

theorem strict_mix (hm : Measurable Y) (hp : ∀ᵐ w ∂Q, 0 < Y w) (hz : 0 < z.re) :
    ‖mix Q Y z 1‖ < 1 := by
  let f (w : W) := MixtureOrbit.mode z (Y w) 1
  have hf : Measurable f := by unfold f MixtureOrbit.mode; fun_prop
  have ha : ∀ᵐ w ∂Q, 0 < 1-‖f w‖ := by
    filter_upwards [hp] with w hw
    rw [sub_pos,show f w = _ from rfl,MixtureOrbit.modulus,mul_one,Real.exp_lt_one_iff]
    exact neg_neg_of_pos (mul_pos hz hw)
  have hi : Integrable f Q := (integrable_const (1:ℝ)).mono' hf.aestronglyMeasurable
    (hp.mono fun _ h => MixtureOrbit.bound hz h zero_le_one)
  have hb : 0 < ∫ w, 1 - ‖f w‖ ∂Q := by
    have hnn := ha.mono fun _ h => h.le
    refine lt_of_le_of_ne (integral_nonneg_of_ae hnn) fun e => ?_
    have he := (integral_eq_zero_iff_of_nonneg_ae hnn ((integrable_const _).sub hi.norm)).mp e.symm
    obtain ⟨w,hw,h₁⟩ := (ha.and he).exists
    exact hw.ne' h₁
  rw [integral_sub (integrable_const _) hi.norm,integral_const,probReal_univ,
    one_smul,sub_pos] at hb
  exact (norm_integral_le_integral_norm f).trans_lt hb

variable [FiniteDimensional ℝ E] [Nontrivial E]

theorem Motion.required (h : Motion P A) (hy : Measurable Y)
    (hp : ∀ᵐ w ∂Q, 0 < Y w) (hs : OperatorStable ((P.prod Q).map (observed A Y))) :
    Integrable (fun w => (Y w)⁻¹) Q := by
  obtain ⟨v,hv,_⟩ := exists_dual_vector' ℝ (0:E)
  have : Nontrivial (Freq E) := ⟨v,0,fun e => by simp [e] at hv⟩
  obtain ⟨ψ,he,hψ⟩ := h.symbols
  have hm := h.mixture hy hp he
  have h₀ : symbol ((P.prod Q).map (observed A Y)) 0 = 1 := by
    have : IsProbabilityMeasure ((P.prod Q).map (observed A Y)) :=
      (Measure.isProbabilityMeasure_map_iff (h.measurable hy).aemeasurable).mpr inferInstance
    simp [symbol,h.dual.zero,wave]
  refine orbit_fast hy hp hm hψ (fun _ hr => h.dual.exponents h.toIncrements he hr)
    (hs.modulus.form (h.continuous hy) h₀ ?_)
  intro u hu
  rw [hm]
  exact strict_mix hy hp (hψ.positive u hu)

#print axioms Motion.required

end NonLocalLib.Application.H3.Projection
