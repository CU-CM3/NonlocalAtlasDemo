module

public import NonLocalLib.Application.H5PathMonitor
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Measurability

/-!
# H5 · Deterministic Feller tests at countably valued times

Meerschaert and Straka, Ann. Probab. 42 (2014), pp. 1701–1702 and 1715–1717.
DOI 10.1214/13-AOP905.
Sum the deterministic-time identities over the fibers of the right
approximation. The deterministic tests have no random-time input.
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

open TopologicalSpace

def readAt (U : Path X → ℝ≥0) (n : ℕ) (b : ℝ≥0) (p : Path X) :=
  p (timeAt false n (U p)+b)

omit [ProperSpace X] [BorelSpace X] in
theorem read_meas (hU : Measurable U) (n : ℕ) (b : ℝ≥0) :
    Measurable (readAt U n b) := by
  classical
  unfold readAt
  simp only [index_value]
  refine Measurable.find (p:=fun k p => near false n (U p) (denseSeq ℝ≥0 k))
    (f:=fun k p => p (denseSeq ℝ≥0 k+b))
    (fun k => slot_meas (denseSeq ℝ≥0 k+b)) ?_ (fun p => near_ex false n (U p))
  intro k
  simp only [near,Bool.false_eq_true,ite_false]
  exact (measurableSet_lt hU measurable_const).inter
    (measurableSet_lt measurable_const (hU.add measurable_const))

omit [ProperSpace X] in
theorem read_integrable [IsFiniteMeasure P] (hU : Measurable U) (n : ℕ) (b : ℝ≥0)
    (f : Phase X) : Integrable (fun p => f (readAt U n b p)) P :=
  (integrable_const ‖f‖).mono'
    ((map_continuous f).measurable.comp (read_meas hU n b)).aestronglyMeasurable
    (Eventually.of_forall fun _ => f.toBCF.norm_coe_le_norm _)

omit [ProperSpace X] in
theorem FixedTests.grid [IsFiniteMeasure P] (h : FixedTests F A P)
    (hu : Usual F P) (hs : Stopping F U) (hb : Sees F U B)
    (n : ℕ) (b : ℝ≥0) (f : Phase X) :
    (∫ p in B, f (readAt U n b p) ∂P) =
      ∫ p in B, A.T b f (readAt U n 0 p) ∂P := by
  have hm (k : ℕ) : MeasurableSet (fiber U B n k) := hu.ambient _ _ (hu.fiber_meas hs hb n k)
  have hd : Pairwise (Function.onFun Disjoint (fiber U B n)) := by
    intro k j hne
    apply Set.disjoint_left.mpr
    exact fun p hp hp' => hne (hp.2.symm.trans hp'.2)
  have he : B = ⋃ k, fiber U B n k := by
    ext p
    simp [fiber]
  conv_lhs => rw [he,integral_iUnion hm hd (read_integrable (hu.time_meas hs) n b f).integrableOn]
  conv_rhs => rw [he,integral_iUnion hm hd (read_integrable (hu.time_meas hs) n 0 (A.T b f)).integrableOn]
  apply tsum_congr
  intro k
  refine Eq.trans ?_ ((h _ b _ (hu.fiber_meas hs hb n k) f).trans ?_)
  · apply integral_congr_ae
    filter_upwards [ae_restrict_mem (hm k)] with p hp
    rw [readAt,index_value,hp.2]
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem (hm k)] with p hp
  rw [readAt,index_value,hp.2,add_zero]

#print axioms FixedTests.grid

end NonLocalLib.Application.H5Path
