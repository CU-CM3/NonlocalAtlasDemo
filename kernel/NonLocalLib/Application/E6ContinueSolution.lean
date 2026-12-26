module

public import NonLocalLib.Application.E6ContinueIdentity
public import NonLocalLib.Application.E6ContinueRegular
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# E6 · The fractional evolution with arbitrary signed data

We use the jump form of the fractional Laplacian, with the normalizing
constant in the jump measure. For the usual PV coefficient take half
that coefficient here. The energy is that of the pressure, not of the
solution. The weak and time-regularity requirements are kept separate.
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.E6Continue
open MeasureTheory Filter Topology Real Set
open E6Mild E6MildTests E6StepMoment E5Tests
open NonLocalLib.Kernel ImplicitFlow ContractiveExtension
open scoped NNReal ENNReal RealInnerProductSpace


open E6Conservation E6TimePairing E12Energy Module
open scoped ContDiff

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] [Nontrivial E]
    {μ : Measure E} [μ.IsAddHaarMeasure] {σ c m : ℝ} {φ : ℝ × E → ℝ}

/-- The jump-energy formulation of Definition 3.1. Every compact C¹
spacetime test satisfies the integration-by-parts identity on each slab.
For tests supported in its interior both end terms vanish. -/
structure Weak (μ : Measure E) (κ : Measure (E × E)) (m : ℝ)
    (f : Lp ℝ 1 μ) (U : ℝ≥0 → Lp ℝ 1 μ) : Prop where
  initial : U 0 = f
  time : Continuous U
  pressure_energy : ∃ G : ℝ → Energy κ, (∀ t > 0, Power κ m (U t.toNNReal) (G t)) ∧
    ∀ a b : ℝ, 0 < a → a ≤ b → MemLp G 2 (volume.restrict (Ioc a b)) ∧
      ∀ φ : ℝ × E → ℝ, ContDiff ℝ 1 φ → HasCompactSupport φ →
        Identity μ κ a b (fun t => U t.toNNReal) G φ

/-- Definition 6.1 in terms of the integrated density of the time derivative. -/
def Strong (μ : Measure E) (κ : Measure (E × E)) (m : ℝ)
    (f : Lp ℝ 1 μ) (U : ℝ≥0 → Lp ℝ 1 μ) : Prop :=
  Weak μ κ m f U ∧ ∀ a > (0:ℝ), ∃ L, Regular μ a L (fun t => U t.toNNReal)

variable {J : Resolver μ} {T : Flow (bounded μ)} {f : Lp ℝ 1 μ}

theorem weak_solution (hσ : σ ∈ Ioo (0:ℝ) 2) (hc : 0 < c) (hm : 0 < m)
    (hT : BoundedFlow (jumps μ σ c) m J T) (hf : Admissible μ m σ f) :
    Weak μ (jumps μ σ c) m f (fun t => T.evolve t f) := by
  let U := fun t : ℝ => T.evolve t.toNNReal f
  let G := fun t => selector (jumps μ σ c) m (U t)
  have hs (a : ℝ) (ha : 0 < a) : ∃ B, Strip μ (jumps μ σ c) m a U G B := by
    obtain ⟨P,B,h⟩ := fractional_strip hσ hm hc hT hf ha
    have he (t : ℝ) (ht : a ≤ t) : G t = P t := selector_eq (h.lift t ht)
    refine ⟨B,h.positive,h.cap,?_,?_,?_⟩
    · intro t ht
      rw [he t ht]
      exact h.lift t ht
    · intro s hs t ht
      rw [he s hs,he t (hs.trans ht.le)]
      exact h.monotone s hs t ht
    intro s hs t ht
    rw [he s hs,he t (hs.trans ht.le)]
    exact h.change s hs t ht
  have h := hT.mild hm f
  refine ⟨h.1,h.2.1,G,fun t ht => ((hs t ht).choose_spec.lift t le_rfl),?_⟩
  intro a b ha hb
  obtain ⟨B,h'⟩ := hs a ha
  exact ⟨h'.bochner (withDensity_absolutelyContinuous _ _) hm
    (h.2.1.comp continuous_real_toNNReal) b,
    fun _ hd hk => integrated hσ hc hm hT ha hb h' hd hk⟩

theorem nonlinear_strong (hσ : σ ∈ Ioo (0:ℝ) 2) (hc : 0 < c) (hm : 0 < m)
    (hn : m ≠ 1) (hT : BoundedFlow (jumps μ σ c) m J T) (hf : Admissible μ m σ f) :
    Strong μ (jumps μ σ c) m f (fun t => T.evolve t f) :=
  ⟨weak_solution hσ hc hm hT hf,
    fun _ ha => ⟨_,nonlinear_regular hσ hm hn hc hT hf ha⟩⟩

#print axioms weak_solution
#print axioms nonlinear_strong

end NonLocalLib.Application.E6Continue
