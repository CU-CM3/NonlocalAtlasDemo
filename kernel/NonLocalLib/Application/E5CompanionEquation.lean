module

public import NonLocalLib.Application.E5CompanionTests
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# E5 · The full time-integrated physical equation for positive-time tests
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.E6Continue
open MeasureTheory Filter Topology Real Set
open E6Mild E6MildTests E6StepMoment E5Tests
open NonLocalLib.Kernel ImplicitFlow ContractiveExtension
open scoped NNReal ENNReal RealInnerProductSpace

namespace Companion
open E5Physical E5Harmonic Spectral Module E6TimePairing
open scoped ContDiff

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] [Nontrivial E]
    {m a b τ : ℝ} {p : powers E} {f g : State E} {U V : ℝ≥0 → State E}
    {G : ℝ → Sobolev E oneOrder} {Φ : ℝ × (E × ℝ) → ℝ}
    {J : Resolver (volume : Measure E)} {T : Flow (bounded (volume : Measure E))}

open Jets (ground)

def Identity (U : ℝ≥0 → State E) (H : ℝ → Dir E) :=
  ∀ Φ : ℝ × (E × ℝ) → ℝ, ContDiff ℝ 1 Φ → HasCompactSupport Φ →
    (∀ z ∈ tsupport Φ, 0 < z.1) →
    ∃ Z : ℝ → Dir E, (∀ t, Derivatives (slice Φ t) (Z t)) ∧
      IntegrableOn (fun t => lin volume (dt (ground Φ) t) (U t.toNNReal)) (Ioi (0:ℝ)) volume ∧
      IntegrableOn (fun t => ⟪H t,Z t⟫) (Ioi (0:ℝ)) volume ∧
      (∫ t in Ioi (0:ℝ), lin volume (dt (ground Φ) t) (U t.toNNReal)) =
      ∫ t in Ioi (0:ℝ), ⟪H t,Z t⟫

theorem identity (h : ∀ a b, 0 < a → a ≤ b → Spectral.Equation oneOrder a b U G) :
    Identity U (lift E ∘ G) := by
  intro Φ hd hk hp
  obtain ⟨a,b,ha,hab,hz,ht⟩ := Jets.time_bounds hk hp
  have hf : ContDiff ℝ 1 (ground Φ) :=
    hd.comp (contDiff_fst.prodMk (contDiff_snd.prodMk contDiff_const))
  obtain ⟨W,hW,hl,hr,he⟩ :=
    h a b ha hab.le (ground Φ) hf (Jets.boundary_compact hk) (fun t h x => hz t h (x,0))
  have hc (t : ℝ) : ContDiff ℝ 1 (slice Φ t) :=
    hd.comp (contDiff_const.prodMk contDiff_id)
  choose Z hZ hw using fun t => full_tests (hc t) (E6BoundedTest.slice_support hk t)
  have heq : (fun t => ⟪G t,W t⟫) = fun t => ⟪(lift E ∘ G) t,Z t⟫ := by
    funext t
    have he' : W t = trace E (Z t) := Clock.same_trace (hW t) (hw t).represents
    rw [Function.comp_apply,lifted_pair,he']
  rw [heq] at hr he
  obtain ⟨hl',hle⟩ := Jets.extend_time ha hl (by
    intro t ht'
    simp only [lin,ht t ht',mul_zero,integral_zero])
  obtain ⟨hr',hre⟩ := Jets.extend_time ha hr (by
    intro t ht'
    rw [zero_field (hZ t) (hz t ht'),inner_zero_right])
  exact ⟨Z,hZ,hl',hr',hle.trans (he.trans hre.symm)⟩

#print axioms identity

end Companion

end NonLocalLib.Application.E6Continue
