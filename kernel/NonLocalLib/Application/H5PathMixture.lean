module

public import NonLocalLib.Application.H5PathFixedLag
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Measurability

/-!
# H5 · Uniqueness with a distributed initial state

Meerschaert and Straka, Ann. Probab. 42 (2014), pp. 1701–1702 and 1715–1717.
DOI 10.1214/13-AOP905.
A stopping-time test against an event gives finite measures whose
initial law need not be a point mass. Ordered cylinders identify
these laws without dividing by the probability of the event.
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


variable {U V : Path X → ℝ≥0} {b : ℝ≥0}

def Evolves (A : Action (Phase X)) (P : Measure (Path X)) : Prop :=
  ∀ (u w : ℝ≥0), u ≤ w → ∀ (I : Finset ℝ≥0), (∀ i ∈ I, i ≤ u) →
    ∀ (D : ℝ≥0 → Set (X × ℝ)), (∀ i, MeasurableSet (D i)) → ∀ f : Phase X,
      (∫ p in strip I D, f (p w) ∂P) =
        ∫ p in strip I D, A.T (w-u) f (p u) ∂P

theorem Evolves.advance [IsFiniteMeasure P] [IsFiniteMeasure Q] (h : Evolves A P) (k : Evolves A Q)
    (hu : u ≤ w) (hi : ∀ i ∈ I, i ≤ u) (hd : ∀ i, MeasurableSet (D i))
    (he : (P.restrict (strip I D)).map (obs u) = (Q.restrict (strip I D)).map (obs u)) :
    (P.restrict (strip I D)).map (obs w) = (Q.restrict (strip I D)).map (obs w) := by
  apply Measure.ext_of_integral_eq_on_compactlySupported
  intro g
  let f : Phase X := ZeroAtInftyContinuousMap.ofClass g
  have hm : ∀ (f : Phase X) (P : Measure (Path X)) (i : ℝ≥0),
      (∫ y, f y ∂P.map (obs i)) = ∫ p, f (p i) ∂P :=
    fun f _ i => integral_map (obs_meas i).aemeasurable
      (map_continuous f).measurable.aestronglyMeasurable
  change (∫ y, f y ∂(P.restrict (strip I D)).map (obs w)) =
    ∫ y, f y ∂(Q.restrict (strip I D)).map (obs w)
  rw [hm,hm,h u w hu I hi D hd,k u w hu I hi D hd,← hm,← hm,he]

theorem Evolves.marginals [IsFiniteMeasure P] [IsFiniteMeasure Q] (h : Evolves A P) (k : Evolves A Q)
    (h₀ : P.map (obs 0) = Q.map (obs 0))
    (hd : ∀ i, MeasurableSet (D i)) (I : Finset ℝ≥0) :
    ∀ w, (∀ i ∈ I, i ≤ w) →
    (P.restrict (strip I D)).map (obs w) = (Q.restrict (strip I D)).map (obs w) := by
  induction I using Finset.induction_on_max with
  | empty =>
    intro w _
    apply h.advance k zero_le (by simp) hd
    simpa [strip] using h₀
  | insert a I ha ih =>
    intro w hw
    apply h.advance k (hw a (Finset.mem_insert_self _ _)) ?_ hd
    · have he := congrArg (fun M : Measure (X × ℝ) => M.restrict (D a))
        (ih a fun i hi => (ha i hi).le)
      have eq : strip (insert a I) D = obs a ⁻¹' D a ∩ strip I D := by
        ext p
        simp [strip,obs,Set.mem_pi]
      simp only [eq]
      simpa only [Measure.restrict_map (obs_meas a) (hd a),
        Measure.restrict_restrict ((obs_meas a) (hd a))] using he
    intro i hi
    rcases Finset.mem_insert.mp hi with h|h
    · exact h.le
    exact (ha i h).le

theorem Evolves.unique [IsFiniteMeasure P] [IsFiniteMeasure Q] (h : Evolves A P) (k : Evolves A Q)
    (h₀ : P.map (obs 0) = Q.map (obs 0)) : P = Q := by
  have hmeasure : P univ = Q univ := by
    simpa only [Measure.map_apply (obs_meas _) MeasurableSet.univ,preimage_univ] using
      congrArg (fun M : Measure (X × ℝ) => M univ) h₀
  apply path_ext hmeasure
  intro I D hD
  have eq := h.marginals k h₀ (D:=D) hD I (I.sup id)
    (fun i hi => Finset.le_sup (f:=id) hi)
  simpa only [Measure.map_apply (obs_meas _) MeasurableSet.univ,preimage_univ,
    Measure.restrict_apply_univ,strip] using congrArg (fun M : Measure (X × ℝ) => M univ) eq

#print axioms Evolves.unique

end NonLocalLib.Application.H5Path
