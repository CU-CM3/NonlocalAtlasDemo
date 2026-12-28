module

public import NonLocalLib.Application.H5PathCanonical
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Measurability

/-!
# H5 · The Feller tests determine the entire path law

Meerschaert and Straka, Ann. Probab. 42 (2014), pp. 1710–1711.
DOI 10.1214/13-AOP905.
Induct on the ordered observations in each rectangle.
Compactly supported continuous tests determine the last marginal.
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.H5Path
open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal

variable {X : Type*} [NormedAddCommGroup X] [ProperSpace X]
    [MeasurableSpace X] [BorelSpace X] {c t s r a v : ℝ} {x : X}
    {z : X × ℝ} {u w : ℝ≥0}

variable {P Q : Measure (Path X)} {A : Action (Phase X)} {L : Family X}
    {I : Finset ℝ≥0} {D : ℝ≥0 → Set (X × ℝ)}

def obs (u : ℝ≥0) (p : Path X) := p u

omit [ProperSpace X] [BorelSpace X] in
theorem obs_meas (u : ℝ≥0) : Measurable (obs (X:=X) u) := slot_meas _

omit [ProperSpace X] [BorelSpace X] in
theorem Governs.initial_law (h : Governs A z P) (k : Governs A z Q) :
    P.map (obs 0) = Q.map (obs 0) := by
  have := h.prob
  have := k.prob
  rw [Measure.map_congr (show obs 0 =ᵐ[P] (fun _ => z) from h.initial),
    Measure.map_congr (show obs 0 =ᵐ[Q] (fun _ => z) from k.initial)]
  simp

theorem Governs.advance (h : Governs A z P) (k : Governs A z Q)
    (hu : u ≤ w) (hi : ∀ i ∈ I, i ≤ u) (hd : ∀ i, MeasurableSet (D i))
    (he : (P.restrict (strip I D)).map (obs u) = (Q.restrict (strip I D)).map (obs u)) :
    (P.restrict (strip I D)).map (obs w) = (Q.restrict (strip I D)).map (obs w) := by
  have := h.prob
  have := k.prob
  apply Measure.ext_of_integral_eq_on_compactlySupported
  intro g
  let f : Phase X := ZeroAtInftyContinuousMap.ofClass g
  have hm : ∀ (f : Phase X) (P : Measure (Path X)) (i : ℝ≥0),
      (∫ y, f y ∂P.map (obs i)) = ∫ p, f (p i) ∂P :=
    fun f _ i => integral_map (obs_meas i).aemeasurable
      (map_continuous f).measurable.aestronglyMeasurable
  change (∫ y, f y ∂(P.restrict (strip I D)).map (obs w)) =
    ∫ y, f y ∂(Q.restrict (strip I D)).map (obs w)
  rw [hm,hm,h.markov u w hu I hi D hd,k.markov u w hu I hi D hd,← hm,← hm,he]

theorem Governs.marginals (h : Governs A z P) (k : Governs A z Q)
    (hd : ∀ i, MeasurableSet (D i)) (I : Finset ℝ≥0) :
    ∀ w, (∀ i ∈ I, i ≤ w) →
    (P.restrict (strip I D)).map (obs w) = (Q.restrict (strip I D)).map (obs w) := by
  induction I using Finset.induction_on_max with
  | empty =>
    intro w _
    apply h.advance k zero_le (by simp) hd
    simpa [strip] using h.initial_law k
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

theorem Governs.unique (h : Governs A z P) (k : Governs A z Q) : P = Q := by
  have := h.prob
  have := k.prob
  apply path_ext (by simp)
  intro I D hD
  have eq := h.marginals k (D:=D) hD I (I.sup id)
    (fun i hi => Finset.le_sup (f:=id) hi)
  simpa only [Measure.map_apply (obs_meas _) MeasurableSet.univ,preimage_univ,
    Measure.restrict_apply_univ,strip] using congrArg (fun M : Measure (X × ℝ) => M univ) eq

#print axioms Governs.unique

end NonLocalLib.Application.H5Path
