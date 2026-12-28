module

public import NonLocalLib.Application.H5PathNatural
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Measurability

/-!
# H5 · Feller tests on the natural filtration

Meerschaert and Straka, Ann. Probab. 42 (2014), pp. 1701–1702 and 1715–1717.
DOI 10.1214/13-AOP905.
A π-system argument extends the defining transition identities from
finite cylinders to arbitrary observed events at a deterministic time.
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

omit [ProperSpace X] in
theorem Governs.natural_tests (h : Governs A z P) :
    FixedTests (natural (X:=X)) A P := by
  have := h.prob
  intro u b B hB g
  have step (E : Set (Path X)) (he : E ∈ prefixSets u) :
      (∫ p in E, g (p (u+b)) ∂P) = ∫ p in E, A.T b g (p u) ∂P := by
    obtain ⟨I,D,hi,hd,rfl⟩ := he
    simpa only [NNReal.coe_add,add_sub_cancel_left] using h.markov u (u+b) le_self_add I hi D hd g
  have total := step univ ⟨∅,fun _ => univ,by simp,fun _ => MeasurableSet.univ,
    by simp [strip]⟩
  rw [Measure.restrict_univ] at total
  have hi (f : Phase X) (v : ℝ≥0) : Integrable (fun p => f (p v)) P :=
    (integrable_const ‖f‖).mono'
      ((map_continuous f).measurable.comp (slot_meas v)).aestronglyMeasurable
      (Eventually.of_forall fun _ => f.toBCF.norm_coe_le_norm _)
  refine MeasurableSpace.induction_on_inter (m:=natural (X:=X) u)
    (C:=fun E _ => (∫ p in E, g (p (u+b)) ∂P) = ∫ p in E, A.T b g (p u) ∂P)
    rfl (prefix_system u) (by simp) step ?_ ?_ B hB
  · intro E he heq
    have he' := natural_ambient u _ he
    rw [setIntegral_compl he' (hi g (u+b)),setIntegral_compl he' (hi (A.T b g) u),total,heq]
  intro E hd he heq
  have hm (i : ℕ) := natural_ambient u _ (he i)
  rw [integral_iUnion hm hd (hi g (u+b)).integrableOn,
    integral_iUnion hm hd (hi (A.T b g) u).integrableOn]
  exact tsum_congr heq

#print axioms Governs.natural_tests

end NonLocalLib.Application.H5Path
