module

public import NonLocalLib.Application.E5HarmonicBoundary
public import NonLocalLib.Application.E5SmoothingEuler
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# E5 · Results for the continuous boundary trace

de Pablo, Quirós, Rodríguez and Vázquez, arXiv:1001.2383v1 (2010).
The boundary conditions here require only the separated tests of
(2.2) and square-integrable extension gradients on positive finite slabs.
The order-one multiplier and the half-space normal derivative agree
by the Dirichlet pairing computed in this development.
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.E5Harmonic
open MeasureTheory Filter Topology Real Set
open E6Mild E6MildTests E6StepMoment E5Tests
open NonLocalLib.Kernel ImplicitFlow ContractiveExtension
open scoped NNReal ENNReal RealInnerProductSpace


open E6Continue E6Continue.Spectral E6TimePairing Module FourierTransform
open scoped ContDiff ComplexConjugate

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] [Nontrivial E]
    {m a b r s : ℝ} {φ ψ : E → ℝ} {ξ z : E}
    {f g : State E} {U V : ℝ≥0 → State E}
    {J : Resolver (volume : Measure E)} {T : Flow (bounded (volume : Measure E))}

open E6Continue.Distribution

variable {G : ℝ → Sobolev E oneOrder} {H : ℝ → Modes E} {η : ℝ → ℝ}


theorem Boundary.path {p : powers E} (hu : Boundary p.val f U) :
    U = ⇑(trajectory E (p,f)) :=
  funext (hu.identify (positive p) (Variation.solved (orderOne p)))

theorem Boundary.fourier {p : powers E} (hu : Boundary p.val f U) :
    FourierStrong oneOrder p.val f U := by
  rw [hu.path]
  exact trajectory_strong p f

-- claim: E5-t2-5@1
/-- Theorem 2.5, p. 7, equation (2.8), including comparison with the
initial data. Both traces may be signed. -/
theorem comparison (hm : 0 < m) (hu : Boundary m f U) (hv : Boundary m g V)
    {s t : ℝ≥0} (hst : s < t) :
    ‖Lp.posPart (U t - V t)‖ ≤ ‖Lp.posPart (U s - V s)‖ := by
  obtain ⟨_,T,hT⟩ := E6EulerFlow.fractional (volume : Measure E) oneOrder
    (coefficient_pos (E := E) oneOrder) hm
  simp only [hu.identify hm hT,hv.identify hm hT]
  exact T.later hst.le f g

-- claim: E5-t5-1@1
/-- Theorem 5.1, p. 15, equation (5.1). Signed boundary mass is
preserved throughout the range fixed in Section 5. -/
theorem mass (p : powers E) (hu : Boundary p.val f U) {t : ℝ≥0} (ht : 0 < t) :
    (∫ x, U t x) = ∫ x, f x :=
  mass_conservation oneOrder (positive p) (above p).le hu.fourier.toFourierWeak ht

open E5SmoothingEuler

-- claim: E5-t2-4@1
/-- Theorem 2.4, p. 7, equation (2.7). The constant precedes the
quantifiers over signed data, solutions and positive times. -/
theorem smoothing_bound (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] [Nontrivial E]
    (p : powers E) :
    ∃ C > (0:ℝ), ∀ f : State E, MemLp (⇑f) ⊤ volume →
      ∀ U, Boundary p.val f U → ∀ t > (0:ℝ≥0),
        eLpNorm (⇑(U t)) ⊤ volume ≤ ENNReal.ofReal
          (C * (t:ℝ)^(-gamma E p.val) * ‖f‖ ^ (gamma E p.val/(finrank ℝ E:ℝ))) := by
  have hc : 0 < coefficient E 1 := coefficient_pos oneOrder
  obtain ⟨C,hC,hs⟩ := E5SmoothingEuler.smoothing (volume : Measure E)
    (positive p) hc p.property
  obtain ⟨J,T,hT⟩ := E6EulerFlow.fractional (volume : Measure E) oneOrder hc (positive p)
  refine ⟨C,hC,?_⟩
  intro f hf U hU t ht
  let v : bounded (volume : Measure E) := ⟨f,hf⟩
  have hu : T.evolve t f = (T.run t v).val := T.agree t v
  have he := hs J hT.equation v t ht (T.run t v).val (hT.limit v t ht)
  rw [hU.identify (positive p) hT t,hu,eLpNorm_exponent_top (Lp.aestronglyMeasurable _)]
  apply eLpNormEssSup_le_of_ae_bound
  simpa only [Real.norm_eq_abs] using he

-- claim: E5-t7-1@1
/-- Theorem 7.1, p. 28. Joint continuity in the uniform L¹ norm
on the closed interval. The map is the restriction of the unique
boundary trajectory of the half-space problem. -/
theorem continuous_dependence (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] [Nontrivial E]
    (t : ℝ≥0) :
    Continuous (segment E t) ∧ ∀ z : powers E × State E,
      Boundary z.1.val z.2 (trajectory E z) ∧
      (∀ U, Boundary z.1.val z.2 U → U = ⇑(trajectory E z)) ∧
      (∀ s : ↥(Icc 0 t), segment E t z s = trajectory E z s.val) :=
  ⟨segment_continuous E t,fun z =>
    ⟨from_fourier (trajectory_strong z.1 z.2).toFourierWeak,fun _ h => h.path,fun _ => rfl⟩⟩

#print axioms dirichlet
#print axioms comparison
#print axioms mass
#print axioms smoothing_bound
#print axioms continuous_dependence

end NonLocalLib.Application.E5Harmonic
