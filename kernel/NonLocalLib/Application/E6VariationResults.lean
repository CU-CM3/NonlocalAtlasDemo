module

public import NonLocalLib.Application.E6VariationDomain
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# E6 · Joint continuity of the original solution map

de Pablo, Quirós, Rodríguez and Vázquez, arXiv:1104.0306v1 (2011),
§10.1, PDF pp. 35–38, Theorem 10.1 and Proposition 10.1.
SHA256 0e97ec416a842660760f7e0d31aa751537ec9835ac9c6c57074ed279eea639b1.
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.E6Continue
open MeasureTheory Filter Topology Real Set
open E6Mild E6MildTests E6StepMoment E5Tests
open NonLocalLib.Kernel ImplicitFlow ContractiveExtension
open scoped NNReal ENNReal RealInnerProductSpace


namespace Spectral
open E6Conservation E12Energy Module FourierTransform
open scoped ContDiff

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]
    {σ c r : ℝ} {φ ψ : E → ℝ} {ξ z : E}

variable [Nontrivial E]

open E6TimePairing
variable {hσ : σ ∈ Ioo (0:ℝ) 2} {m a b : ℝ} {W : Sobolev E hσ}
    {P Q : Energy (bond E σ)} {w : E → ℝ}
    {f : Lp ℝ 1 (volume : Measure E)} {U : ℝ≥0 → Lp ℝ 1 (volume : Measure E)}

variable {J : Resolver (volume : Measure E)} {T : Flow (bounded (volume : Measure E))}
    {g : State E} {V : ℝ≥0 → State E}

open E6Dissipation E6Coercivity E6EulerSpatial
variable {h p q K B : ℝ}

namespace Variation
open Metric
variable {s d r₀ : ℝ} {S M H : ℕ → ℝ} {v : ℕ → E → ℝ}

variable {R : ℕ → Resolver (volume : Measure E)} {u y : bounded (volume : Measure E)}

variable {F : ℕ → Flow (bounded (volume : Measure E))} {t τ : ℝ≥0} {τs : ℕ → ℝ≥0}

theorem simultaneous {Z : ℕ → domain E} {z : domain E} (hz : Tendsto Z atTop (𝓝 z)) :
    Sequence z.val.1 z.val.2 1 (resolver z) (fun n => (Z n).val.1)
      (fun n => (Z n).val.2) (fun _ => 1) (fun n => resolver (Z n)) := by
  have h := continuous_subtypeVal.continuousAt.tendsto.comp hz
  exact ⟨systems z,fun n => systems (Z n),h.fst_nhds,h.snd_nhds,tendsto_const_nhds⟩

/-- Proposition 10.1, p. 36, with any fixed positive resolvent parameter. -/
theorem elliptic {Z : ℕ → domain E} {z : domain E} (hz : Tendsto Z atTop (𝓝 z))
    (hr : 0 < r) (u : bounded (volume : Measure E)) :
    Tendsto (fun n => (resolver (Z n) r u).val) atTop (𝓝 (resolver z r u).val) :=
  ((simultaneous hz).fixed hr).resolvents u

theorem paths (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] [Nontrivial E] :
    Continuous (solution E) := by
  apply ContinuousMap.continuous_of_continuous_uncurry
  apply continuous_iff_seqContinuous.mpr
  intro x z hx
  exact (simultaneous hx.fst_nhds.fst_nhds).evolve (solved z.1.1) (fun n => solved (x n).1.1)
    hx.snd_nhds hx.fst_nhds.snd_nhds

theorem canonical (z : domain E) (f : State E) :
    Mild (resolver z) f (solution E (z,f)) ∧
    (∀ U, FourierWeak z.property.2.1 z.val.1 f U → U = ⇑(solution E (z,f))) ∧
    (InitialData z.val.1 z.val.2 f → FourierStrong z.property.2.1 z.val.1 f
      (solution E (z,f))) := by
  have hid : ∀ U, FourierWeak z.property.2.1 z.val.1 f U → U = ⇑(solution E (z,f)) :=
    fun _ hu => funext (hu.identify z.property.1 (solved z))
  refine ⟨(solved z).mild z.property.1 f,hid,fun hf => ?_⟩
  obtain ⟨U,hu⟩ := exists_strong z.property.2.1 z.property.1 f hf
  rw [← hid U hu.toFourierWeak]
  exact hu

end Variation

open Variation

-- claim: E6-t10-1@1
/-- Theorem 10.1, p. 35. The first component of the input lies in the
paper's dimension-dependent parameter domain and the second is signed
L¹ data. The codomain has the compact-open topology, hence convergence
is uniform in L¹ on each bounded time interval, including time zero.
The map gives the mild evolution and agrees with every Fourier weak
solution. For the data of Theorem 8.3 it gives the strong solution. -/
theorem joint_continuity (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] [Nontrivial E] :
    Continuous (solution E : domain E × State E → C(ℝ≥0,State E)) ∧
    ∀ (z : domain E) (f : State E),
      Mild (resolver z) f (solution E (z,f)) ∧
      (∀ U, FourierWeak z.property.2.1 z.val.1 f U → U = ⇑(solution E (z,f))) ∧
      (InitialData z.val.1 z.val.2 f → FourierStrong z.property.2.1 z.val.1 f
        (solution E (z,f))) :=
  ⟨paths E,canonical⟩

#print axioms joint_continuity

end Spectral

end NonLocalLib.Application.E6Continue
