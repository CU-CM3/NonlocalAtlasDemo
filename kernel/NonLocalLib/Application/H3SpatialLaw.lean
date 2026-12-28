module

public import NonLocalLib.Application.H3SpatialResolved
public import NonLocalLib.Application.H3MatrixTransfer
public import NonLocalLib.Application.H3BlocksRate
public import NonLocalLib.Kernel.DeterministicLimits
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-!
# H3 · Deriving the spatial finite-dimensional convergence

The single-time input is (2.8) at integer indices. The same exponent
in the matrix normalization and the operator Lévy motion gives K(1/t)
for increments of length t. Arbitrary observation vectors follow by
independent blocks, including repeated or unordered times.
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.H3.Jump

open MeasureTheory Set Filter Topology
open scoped RealInnerProductSpace ENNReal
open NonLocalLib.Kernel NonLocalLib.Application.H3Fifth
open ProbabilityTheory Spatial LimitWalk Stopping
open Skorokhod
open IndependentLimits Clock Payoff

variable {Ω W E : Type*} [MeasurableSpace Ω] [MeasurableSpace W]
    {P : Measure Ω} {Q : Measure W} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
    [SecondCountableTopology E] {Y : ℕ → Ω → E} {B : ℝ → E ≃L[ℝ] E}
    {A : W → ℝ → E} {a δ ε η r T : ℝ} {k m n : ℕ} {F : E ≃L[ℝ] E}

variable {N : ℝ → ℕ} {u : ℕ → ℝ} {s t h : ℝ}

variable {K : ℝ → E →L[ℝ] E} [SecondCountableTopology (E →L[ℝ] E)]

/-- The spatial inputs of Section 2. Here K(r) is the matrix r^(-E)
and therefore K(1/t) is t^E for t>0. The limit has independent
increments. No convergence at fractional times is assumed. -/
structure Attraction (P : Measure Ω) (Q : Measure W) [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (Y : ℕ → Ω → E) (B : ℝ → E ≃L[ℝ] E) (K : ℝ → E →L[ℝ] E) (A : W → ℝ → E) : Prop
    extends Sample P Y where
  unit : TendstoInDistribution (normalized (integer B) Y) atTop
    (fun w => A w 1) (fun _ => P) Q
  regular : Matrix.Varying B K
  paths : ∀ w, IsCadlag (A w)
  eval : ∀ t, Measurable (fun w => A w t)
  start : ∀ᵐ w ∂Q, A w 0 = 0
  law : ∀ s t, 0 ≤ s → s < t → IdentDistrib (fun w => A w t-A w s)
    (fun w => K ((t-s)⁻¹) (A w 1)) Q Q

namespace Attraction
variable (p : Attraction P Q Y B K A)
include p

omit [SecondCountableTopology E] in
theorem varying (hs : 0 ≤ s) (ht : s < t) :
    Tendsto (fun r => Matrix.quotient B r (amount s t r)) atTop (𝓝 (K ((t-s)⁻¹))) := by
  apply tendsto_iff_seq_tendsto.mpr
  intro u hu
  have h₁ := tendsto_natCast_atTop_atTop (R := ℝ) |>.comp ((amount_limit hs ht).comp hu)
  have h₂ := ((amount_rate hs ht).inv₀ (sub_pos.mpr ht).ne').comp hu
  exact p.regular.transfer hu h₁ (inv_pos.mpr (sub_pos.mpr ht))
    (by simpa only [Function.comp_def,inv_div] using h₂)

theorem piece (hs : 0 ≤ s) (ht : s < t) :
    TendstoInDistribution
      (fun r ω => run r (B r).toContinuousLinearMap Y ω t - run r (B r).toContinuousLinearMap Y ω s)
      atTop (fun w => A w t-A w s) (fun _ => P) Q := by
  let _ := borel (E →L[ℝ] E)
  have : BorelSpace (E →L[ℝ] E) := ⟨rfl⟩
  have hl := pair (deterministic (p.varying hs ht)) (follow p.unit (amount_limit hs ht))
    (fun _ => indepFun_const_left _ _) (indepFun_const_left _ _)
  have hi := hl.continuous_comp (g := fun d : (E →L[ℝ] E) × E => d.1 d.2) (by fun_prop)
  refine IndependentLimits.same hi ?_ (p.law _ _ hs ht).symm
  intro r
  have he : (fun ω => Matrix.quotient B r (amount s t r)
      (normalized (integer B) Y (amount s t r) ω)) =
      (fun ω => (B r).toContinuousLinearMap (walk Y (amount s t r) ω)) := by
    funext ω
    exact congrArg (B r) (ContinuousLinearEquiv.symm_apply_apply _ _)
  refine IdentDistrib.trans ?_ (interval p.meas p.indep p.same r (B r).toContinuousLinearMap hs ht).symm
  exact IdentDistrib.of_ae_eq
    (((interval p.meas p.indep p.same r (B r).toContinuousLinearMap hs ht).aemeasurable_snd).congr
      (Eventually.of_forall (congrFun he.symm))) (Eventually.of_forall (congrFun he))

theorem marginals {I : Type*} [Fintype I] (hi : Separated I Q A) :
    SpatialMarginals I P Q B Y A := by
  intro d
  have h₀ (r : ℝ) : ∀ᵐ ω ∂P, run r (B r).toContinuousLinearMap Y ω 0 = 0 := by
    simp [run,walk]
  exact IndependentLimits.vector h₀ p.start
    (fun r => separated p.meas p.indep r (B r).toContinuousLinearMap) hi
    (fun _ _ hs ht => p.piece hs ht) (fun i => max (d i) 0) (fun _ => le_max_right _ _)

#print axioms marginals
end Attraction

end NonLocalLib.Application.H3.Jump
