module

public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Probability.Martingale.Basic
public import NonLocalLib.Application.H5ClockAdmissible
public import NonLocalLib.Application.H5PathCylinderTests
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# H5 · One-step laws and compactly supported generator tests
-/

@[expose] public section
noncomputable section

namespace NonLocalLib.Application.H5Path
open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal

open H5 H5RoundTwo ProbabilityTheory
variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [MeasurableSpace X] [BorelSpace X] [ProperSpace X] {d : ℕ}
    {A : Action (Phase X)} {F : Coefficients X d}
    {D : Set (Phase X)} {L : Family X} {f : Payoff X} {C s t : ℝ}

variable {K : X → Measure (X × ℝ)} {z : X × ℝ} {du : Measure ℝ≥0}

variable {m i j n : ℕ} {c B R : ℝ}

/-- A single frozen Euler step. Its increment law is specified by the
Lévy exponent. A particular representation of the noise need not be
independent of the clock. -/
structure Frozen (X : Type*) [NormedAddCommGroup X] [NormedSpace ℝ X]
    [MeasurableSpace X] where
  step : ℝ → X × ℝ → Measure (X × ℝ)
  meas : ∀ h, 0 ≤ h → Measurable (step h)
  prob : ∀ h, 0 ≤ h → ∀ z, IsProbabilityMeasure (step h z)
  symbol : X × ℝ → StrongDual ℝ (X × ℝ) → ℂ
  exponent : ∀ h : ℝ, 0 ≤ h → ∀ z ξ, charFunDual (step h z) ξ =
    Complex.exp ((ξ z : ℂ) * Complex.I) * Complex.exp ((h : ℂ) * symbol z ξ)

namespace Frozen
variable (W : Frozen X)

def grid (W : Frozen X) (h : ℝ) (z : X × ℝ) : ℕ → Measure (X × ℝ)
  | 0 => Measure.dirac z
  | n+1 => (grid W h z n).bind (W.step h)

omit [ProperSpace X] [BorelSpace X] in
theorem grid_prob (ht : 0 ≤ t) (z : X × ℝ) (n : ℕ) :
    IsProbabilityMeasure (W.grid t z n) := by
  induction n with
  | zero => rw [grid]; infer_instance
  | succ n ih =>
    rw [grid]
    exact mix_prob (W.meas t ht) (W.prob t ht)

#print axioms grid_prob

end Frozen

end NonLocalLib.Application.H5Path

namespace NonLocalLib.Application.H5Path
open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal

open H5 H5RoundTwo ProbabilityTheory
variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [MeasurableSpace X] [BorelSpace X] [ProperSpace X] {d : ℕ}
    {A : Action (Phase X)} {F : Coefficients X d}
    {D : Set (Phase X)} {L : Family X} {f : Payoff X} {C s t : ℝ}

variable {K : X → Measure (X × ℝ)} {z : X × ℝ} {du : Measure ℝ≥0}

variable {m i j n : ℕ} {c B R : ℝ}

omit [NormedSpace ℝ X] [MeasurableSpace X] [BorelSpace X] [ProperSpace X] in
theorem phase_error (f : Phase X) {ε : ℝ} (he : 0 < ε) :
    ∃ R : ℝ, 0 ≤ R ∧ ∀ x y, |f x - f y| ≤ ε + R * ‖x-y‖ ^ 2 := by
  obtain ⟨δ,hδ,h⟩ := Metric.uniformContinuous_iff.mp
    (ZeroAtInftyContinuousMap.uniformContinuous f) ε he
  let R := 2*‖f‖ / δ^2
  have hr : 0 ≤ R := by unfold R; positivity
  refine ⟨R,hr,?_⟩
  intro x y
  by_cases hx : dist x y < δ
  · rw [← Real.dist_eq]
    exact (h hx).le.trans (le_add_of_nonneg_right (by positivity))
  have hd := le_of_not_gt hx
  rw [dist_eq_norm] at hd
  have hb : |f x-f y| ≤ 2*‖f‖ := by
    exact (abs_sub _ _).trans ((add_le_add (phase_le f x) (phase_le f y)).trans_eq
      (two_mul _).symm)
  refine hb.trans ?_
  have hh : R * δ^2 = 2*‖f‖ := div_mul_cancel₀ _ (pow_ne_zero _ hδ.ne')
  exact hh.symm.le.trans ((mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ hδ.le hd 2) hr).trans (le_add_of_nonneg_left he.le))

omit [NormedSpace ℝ X] [ProperSpace X] [BorelSpace X] in
theorem start_eval (hc : ∀ y, Governs A y (L y)) (z : X × ℝ) (u : ℝ≥0) (f : Phase X) :
    (∫ p, f (p u) ∂L z) = A.T u f z := by
  have := (hc z).prob
  have he := (hc z).markov 0 u zero_le ∅ (by simp)
    (fun _ => univ) (fun _ => MeasurableSet.univ) f
  have hs : strip (X:=X) ∅ (fun _ => univ) = univ := by ext; simp [strip]
  rw [hs,Measure.restrict_univ,NNReal.coe_zero,sub_zero] at he
  refine he.trans ?_
  have hh : (fun p : Path X => A.T u f (p 0)) =ᵐ[L z] fun _ => A.T u f z :=
    (hc z).initial.mono fun _ hp => congrArg (A.T u f) hp
  rw [integral_congr_ae hh,integral_const,probReal_univ,one_smul]

omit [NormedSpace ℝ X] [ProperSpace X] [MeasurableSpace X] [BorelSpace X] in
theorem additive_by_evaluation
    (h : ∀ z c t, 0 ≤ t → ∀ f : Phase X,
      A.T t f (move c z) = A.T t (translate c f) z) : Additive A := by
  intro c x y hg
  refine ((translate c).continuous.continuousAt.tendsto.comp hg).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  simp only [Function.comp_apply,map_smul,map_sub]
  have he : translate c (A.T t x) = A.T t (translate c x) := by
    ext z
    exact h z c t (le_of_lt ht) x
  rw [he]

#print axioms phase_error
#print axioms start_eval
#print axioms additive_by_evaluation

end NonLocalLib.Application.H5Path

namespace NonLocalLib.Application.H5Path
open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal

open H5 H5RoundTwo ProbabilityTheory
variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [MeasurableSpace X] [BorelSpace X] [ProperSpace X] {d : ℕ}
    {A : Action (Phase X)} {F : Coefficients X d}
    {D : Set (Phase X)} {L : Family X} {f : Payoff X} {C s t : ℝ}

variable {K : X → Measure (X × ℝ)} {z : X × ℝ} {du : Measure ℝ≥0}

variable {m i j n : ℕ} {c B R : ℝ}
variable {Ω I G₀ G₁ : Type*} [MeasurableSpace Ω] [MeasurableSpace I]
    [NormedAddCommGroup G₀] [NormedAddCommGroup G₁] {μ : Measure Ω} {ν : Measure I}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] {r : ℝ≥0} {W : Frozen X}

variable {D₀ : Type*} [MeasurableSpace D₀]

/-- A frozen increment uses fresh randomness. The Fourier condition
only refers to the single noise block at a deterministic state. -/
structure FreshBlock (μ : Measure Ω) (D₀ : Type*) [MeasurableSpace D₀]
    (W : Frozen X) (t : ℝ) (u v : Ω → X × ℝ) where
  mark : Ω → D₀
  shiftBy : X × ℝ → D₀ → X × ℝ
  input : Measurable u
  measurable : Measurable mark
  joint : Measurable (Function.uncurry shiftBy)
  indep : IndepFun u mark μ
  update : ∀ᵐ p ∂μ, v p = shiftBy (u p) (mark p) + u p
  law : ∀ x ξ, charFunDual ((μ.map mark).map (shiftBy x)) ξ =
    Complex.exp ((t:ℂ) * W.symbol x ξ)

theorem FreshBlock.fixed {u v : Ω → X × ℝ}
    (h : FreshBlock μ D₀ W t u v) (ht : 0 ≤ t) (z : X × ℝ) :
    (μ.map h.mark).map (fun q => h.shiftBy z q + z) = W.step t z := by
  have := W.prob t ht z
  have hm : Measurable (h.shiftBy z) := h.joint.comp (measurable_const.prodMk measurable_id)
  rw [show (fun q => h.shiftBy z q + z) = (fun y => y+z) ∘ h.shiftBy z from rfl,
    ← Measure.map_map (show Measurable (fun y => y + z) from measurable_id.add_const _) hm]
  apply Measure.ext_of_charFunDual
  funext ξ
  rw [charFunDual_map_add_const,h.law,W.exponent t ht,mul_comm]

theorem FreshBlock.oneStep {u v : Ω → X × ℝ}
    (h : FreshBlock μ D₀ W t u v) (ht : 0 ≤ t) :
    μ.map v = (μ.map u).bind (W.step t) := by
  let J := fun p : (X × ℝ) × D₀ => h.shiftBy p.1 p.2 + p.1
  have hJ : Measurable J := h.joint.add measurable_fst
  have hp := h.indep.map_prod_eq_prod_map_map h.input.aemeasurable h.measurable.aemeasurable
  have he : μ.map v = ((μ.map u).prod (μ.map h.mark)).map J := by
    rw [← hp,Measure.map_map hJ (h.input.prodMk h.measurable)]
    exact Measure.map_congr h.update
  rw [he]
  ext s hs
  rw [Measure.map_apply hJ hs,Measure.prod_apply (hJ hs),
    Measure.bind_apply hs (W.meas t ht).aemeasurable]
  apply lintegral_congr
  intro x
  have hm : Measurable (h.shiftBy x) := h.joint.comp (measurable_const.prodMk measurable_id)
  rw [← h.fixed ht x,Measure.map_apply (show Measurable (fun q => h.shiftBy x q + x) from hm.add_const x) hs]
  rfl

#print axioms FreshBlock.fixed
#print axioms FreshBlock.oneStep

end NonLocalLib.Application.H5Path

namespace NonLocalLib.Application.H5Path
open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal

open H5 H5RoundTwo ProbabilityTheory
variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [MeasurableSpace X] [BorelSpace X] [ProperSpace X] {d : ℕ}
    {A : Action (Phase X)} {F : Coefficients X d}
    {D : Set (Phase X)} {L : Family X} {f : Payoff X} {C s t : ℝ}

variable {K : X → Measure (X × ℝ)} {z : X × ℝ} {du : Measure ℝ≥0}

variable {P Q : Measure (Path X)} {u r : ℝ≥0} {B : Set (Path X)}
    {φ ψ : Phase X} {c : ℝ}

omit [ProperSpace X] [NormedSpace ℝ X] in
theorem test_int (P : Measure (Path X)) [IsFiniteMeasure P] (u : ℝ≥0) (φ : Phase X) :
    Integrable (fun p => φ (p u)) P :=
  (integrable_const ‖φ‖).mono'
    ((map_continuous φ).measurable.comp (slot_meas u)).aestronglyMeasurable
    (Eventually.of_forall fun _ => φ.toBCF.norm_coe_le_norm _)

#print axioms test_int

end NonLocalLib.Application.H5Path

namespace NonLocalLib.Application.H5Path
open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal

open H5 H5RoundTwo ProbabilityTheory
variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [MeasurableSpace X] [BorelSpace X] [ProperSpace X] {d : ℕ}
    {A : Action (Phase X)} {F : Coefficients X d}
    {D : Set (Phase X)} {L : Family X} {f : Payoff X} {C s t : ℝ}

variable {K : X → Measure (X × ℝ)} {z : X × ℝ} {du : Measure ℝ≥0}

variable {P Q : Measure (Path X)} {u r : ℝ≥0} {B : Set (Path X)}
    {φ ψ : Phase X} {c : ℝ}

def Test2 (φ : Phase X) := ContDiff ℝ 2 φ ∧ HasCompactSupport φ

omit [MeasurableSpace X] [BorelSpace X] [ProperSpace X] in
theorem Test2.move (h : Test2 φ) (c : ℝ) : Test2 (translate c φ) := by
  refine ⟨h.1.comp (f:=H5Path.move c)
    (contDiff_fst.prodMk (contDiff_snd.add contDiff_const)),?_⟩
  exact h.2.comp_homeomorph
    ((Homeomorph.refl X).prodCongr (Homeomorph.addRight c))

#print axioms Test2.move

end NonLocalLib.Application.H5Path
