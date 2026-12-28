module

public import NonLocalLib.Application.H5PathVisible
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Measurability

/-!
# H5 · Raw stopping by countable right approximations

Meerschaert and Straka, Ann. Probab. 42 (2014), pp. 1701–1702 and 1715–1717.
DOI 10.1214/13-AOP905.
The Feller input below uses deterministic operational instants only.
For each random instant choose from a countable dense set strictly
after it. A fiber of that choice is observed at its chosen instant.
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

def FixedTests (F : Flow X) (A : Action (Phase X)) (P : Measure (Path X)) : Prop :=
  ∀ (u b : ℝ≥0) (B : Set (Path X)), MeasurableSet[F u] B → ∀ f : Phase X,
    (∫ p in B, f (p (u+b)) ∂P) = ∫ p in B, A.T b f (p u) ∂P

omit [ProperSpace X] [BorelSpace X] in
theorem Usual.time_meas (hu : Usual F P) (hs : Stopping F U) : Measurable U :=
  measurable_of_Iic fun u => hu.ambient _ _ (hs u)

open TopologicalSpace

open Classical in
def index (n : ℕ) (u : ℝ≥0) : ℕ := Nat.find (near_ex false n u)

theorem index_meas (n : ℕ) : Measurable (index n) := by
  classical
  refine measurable_find (near_ex false n) ?_
  intro k
  simp only [near,Bool.false_eq_true,ite_false]
  measurability

theorem index_value (n : ℕ) (u : ℝ≥0) :
    timeAt false n u = denseSeq ℝ≥0 (index n u) := by
  classical
  simp [timeAt,index]

theorem index_lt (n : ℕ) (u : ℝ≥0) :
    u < denseSeq ℝ≥0 (index n u) := by
  rw [← index_value]
  exact (show u < timeAt false n u ∧ timeAt false n u < u + delta n from time_bounds false n u).1

def fiber (U : Path X → ℝ≥0) (B : Set (Path X)) (n k : ℕ) :=
  B ∩ {p | index n (U p) = k}

omit [ProperSpace X] [BorelSpace X] in
theorem Usual.fiber_meas (hu : Usual F P) (hs : Stopping F U)
    (hb : Sees F U B) (n k : ℕ) :
    MeasurableSet[F (denseSeq ℝ≥0 k)] (fiber U B n k) := by
  let u := denseSeq ℝ≥0 k
  have he : fiber U B n k = (B ∩ {p | U p ≤ u}) ∩ {p | index n (min (U p) u) = k} := by
    ext p
    simp only [fiber,mem_inter_iff,mem_ofPred_eq]
    constructor
    · rintro ⟨hp,hk⟩
      have ht := index_lt n (U p)
      rw [hk] at ht
      exact ⟨⟨hp,ht.le⟩,by rw [min_eq_left ht.le,hk]⟩
    rintro ⟨⟨hp,ht⟩,hk⟩
    exact ⟨hp,by rwa [min_eq_left ht] at hk⟩
  rw [he]
  exact (hb u).inter ((index_meas n).comp (hu.cap hs u) (measurableSet_singleton k))

#print axioms Usual.fiber_meas

end NonLocalLib.Application.H5Path
