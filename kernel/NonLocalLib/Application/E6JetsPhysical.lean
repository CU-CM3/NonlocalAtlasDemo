module

public import NonLocalLib.Application.E6JetsField
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# E6 · From the trace identity to all compact spacetime tests
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.E6Continue
open MeasureTheory Filter Topology Real Set
open E6Mild E6MildTests E6StepMoment E5Tests
open NonLocalLib.Kernel ImplicitFlow ContractiveExtension
open scoped NNReal ENNReal RealInnerProductSpace

namespace Jets

open E5Harmonic E5Physical Module
open scoped ContDiff

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] [Nontrivial E]
    {F : E × ℝ → ℝ} {r R σ : ℝ} {hσ : σ ∈ Ioo (0:ℝ) 2}

open E6TimePairing Spectral

def ground (Φ : ℝ × (E × ℝ) → ℝ) (z : ℝ × E) := Φ (z.1,z.2,0)

omit [InnerProductSpace ℝ E] [Nontrivial E] [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] in
theorem boundary_compact {Φ : ℝ × (E × ℝ) → ℝ} (hk : HasCompactSupport Φ) :
    HasCompactSupport (ground Φ) := by
  let proj := fun z : ℝ × (E × ℝ) => (z.1,z.2.1)
  have hs : IsCompact (proj '' tsupport Φ) :=
    IsCompact.image hk (continuous_fst.prodMk (continuous_fst.comp continuous_snd))
  apply IsCompact.of_isClosed_subset hs (isClosed_tsupport _)
  exact closure_minimal (fun z h => ⟨(z.1,z.2,0),subset_tsupport Φ h,rfl⟩) hs.isClosed

def TestEquation (hσ : σ ∈ Ioo (0:ℝ) 2) (a b : ℝ)
    (U : ℝ≥0 → State E) (H : ℝ → Layer.Dir E hσ) :=
  ∀ Φ : ℝ × (E × ℝ) → ℝ, ContDiff ℝ 1 Φ → HasCompactSupport Φ →
    (∀ t, t ∉ Ioo a b → ∀ z, Φ (t,z) = 0) →
    ∃ Z : ℝ → Layer.Dir E hσ, (∀ t, Gradient hσ (slice Φ t) (Z t)) ∧
      IntegrableOn (fun t => lin volume (dt (ground Φ) t) (U t.toNNReal)) (Ioc a b) volume ∧
      IntegrableOn (fun t => ⟪H t,Z t⟫) (Ioc a b) volume ∧
      (∫ t in Ioc a b, lin volume (dt (ground Φ) t) (U t.toNNReal)) =
      Clock.mu σ * (∫ t in Ioc a b, ⟪H t,Z t⟫)

theorem physical_tests {U : ℝ≥0 → State E} {H : ℝ → Layer.Dir E hσ} {a b : ℝ}
    (h : Clock.WeakIdentity hσ a b U H) : TestEquation hσ a b U H := by
  intro Φ hd hk hz
  have hf : ContDiff ℝ 1 (ground Φ) :=
    hd.comp (contDiff_fst.prodMk (contDiff_snd.prodMk contDiff_const))
  have ht := (h (ground Φ) hf (boundary_compact hk) (fun t h x => hz t h (x,0))).2
  have hc (t : ℝ) : ContDiff ℝ 1 (slice Φ t) :=
    hd.comp (contDiff_const.prodMk contDiff_id)
  choose Z _ hZ he using fun t => smooth_field hσ (hc t) (E6BoundedTest.slice_support hk t)
  exact ⟨Z,hZ,ht Z he⟩

#print axioms physical_tests

end Jets

end NonLocalLib.Application.E6Continue
