module

public import NonLocalLib.Application.H5PathQuasiRaw
public import NonLocalLib.Application.H5PathStartLeading
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Measurability

/-!
# H5 · Operational assumptions for the physical laws

Meerschaert and Straka, Ann. Probab. 42 (2014), pp. 1701–1703, 1708–1710 and 1715–1717.
DOI 10.1214/13-AOP905.
The process is given by its probability kernel of càdlàg paths,
its initial condition, adapted coordinates, the usual conditions
separately for each initial state, and deterministic Feller tests.
Both raw stopping properties are conclusions.
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.H5Path
open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal

open H5 H5RoundTwo ProbabilityTheory

variable {X : Type*} [NormedAddCommGroup X] [ProperSpace X]
    [MeasurableSpace X] [BorelSpace X] {c t s r a v : ℝ} {x : X}
    {z : X × ℝ} {u w : ℝ≥0}

variable {P Q : Measure (Path X)} {A : Action (Phase X)} {L : Family X}
    {I : Finset ℝ≥0} {D : ℝ≥0 → Set (X × ℝ)}

variable {f : Payoff X} {C : ℝ}

variable {F : Flow X} {T : Path X → ℝ} {B : Set (Path X)}
    {p : Path X} {d : ℝ}


variable {J : X × ℝ → Flow X}

structure FellerData (A : Action (Phase X)) (L : Family X) (J : X × ℝ → Flow X) : Prop where
  meas : Measurable L
  prob : ∀ z, IsProbabilityMeasure (L z)
  initial : ∀ z, ∀ᵐ p ∂L z, p 0 = z
  regular : ∀ z, ∀ᵐ p ∂L z, Regular p
  adapted : ∀ z, Adapted (J z)
  usual : ∀ z, Usual (J z) (L z)
  tests : ∀ z, FixedTests (J z) A (L z)

omit [ProperSpace X] [BorelSpace X] in
theorem FellerData.canonical (h : FellerData A L J) : Canonical A L := by
  refine ⟨fun z => ⟨h.prob z,h.initial z,?_⟩,h.regular⟩
  intro u w hw I hi D hd f
  have hb : MeasurableSet[J z u] (strip I D) := by
    have he : strip I D = ⋂ i ∈ I, obs i ⁻¹' D i := by
      ext p
      simp only [strip,obs,mem_preimage,Set.mem_pi,Finset.mem_coe,mem_iInter]
    rw [he]
    apply MeasurableSet.biInter I.countable_toSet
    intro i ht
    exact (h.usual z).increasing (hi _ ht) _ (h.adapted z i (hd i))
  simpa only [add_tsub_cancel_of_le hw,NNReal.coe_sub hw] using
    h.tests z u (w-u) _ hb f

theorem FellerData.raw (h : FellerData A L J) : Startwise L J := by
  refine ⟨h.meas,h.adapted,h.usual,?_,?_⟩
  · intro z
    have := h.prob z
    exact (h.tests z).strong h.canonical h.meas (h.usual z) (h.adapted z) (h.regular z)
  intro z
  have := h.prob z
  exact (h.tests z).quasi h.canonical h.meas (h.usual z) (h.adapted z) (h.regular z)

#print axioms FellerData.raw

end NonLocalLib.Application.H5Path
