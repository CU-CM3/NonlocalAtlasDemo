module

public import NonLocalLib.Application.H5PathExtendedField
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Measurability

/-!
# H5 · Measurable evaluation at finite optional times

Meerschaert and Straka, Ann. Probab. 42 (2014), pp. 1701–1702 and 1708–1709.
DOI 10.1214/13-AOP905.
Choose a real representative equal to the time on its finite part and zero on the infinite part. Subsequent identities use the finite part only.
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

variable {H : ℝ → Info X} {U : Extended X} {g : X × ℝ≥0 → ℝ}

omit [ProperSpace X] [BorelSpace X] in
theorem CutTime.null_cut (hu : CutTime H U) (hh : CompleteHistory P H) (t : ℝ) :
    NullMeasurableSet {p | U p ≤ (t : WithTop ℝ)} P := hh.ambient _ _ (hu _)

omit [ProperSpace X] [BorelSpace X] in
theorem CutTime.finite_event (hu : CutTime H U) (hh : CompleteHistory P H) :
    NullMeasurableSet {p | U p ≠ ⊤} P := by
  have he : {p | U p ≠ ⊤} = ⋃ n : ℕ, {p | U p ≤ ((n:ℝ) : WithTop ℝ)} := by
    ext p
    simp only [mem_ofPred_eq,mem_iUnion]
    exact ⟨finite_level,fun ⟨_,hn⟩ => (lt_of_le_of_lt hn (WithTop.coe_lt_top _)).ne⟩
  rw [he]
  exact NullMeasurableSet.iUnion fun _ => hu.null_cut hh _

omit [ProperSpace X] [BorelSpace X] in
theorem CutTime.read_meas (hu : CutTime H U) (hh : CompleteHistory P H) :
    Measurable (readTime U ∘ rawMap P) := by
  apply measurable_of_Iic
  intro t
  change NullMeasurableSet {p | readTime U p ≤ t} P
  by_cases h : 0 ≤ t
  · have he : {p | readTime U p ≤ t} =
        {p | U p ≤ (t : WithTop ℝ)} ∪ {p | U p ≠ ⊤}ᶜ := by
      ext p
      simp only [readTime,mem_ofPred_eq,mem_union,mem_compl_iff]
      cases U p <;> simp [h]
    rw [he]
    exact (hu.null_cut hh _).union (hu.finite_event hh).compl
  have he : {p | readTime U p ≤ t} = {p | U p ≤ (t : WithTop ℝ)} := by
    ext p
    simp only [readTime,mem_ofPred_eq]
    cases U p <;> simp [h]
  rw [he]
  exact hu.null_cut hh _

def outcome (g : X × ℝ≥0 → ℝ) (d : ℝ) (T : Path X → ℝ) (p : Path X) :=
  g (leading (T p+d) p)

theorem outcome_integrable [IsFiniteMeasure P]
    (ht : Measurable (T ∘ rawMap P)) (hg : Measurable g) (hb : ∀ y, |g y| ≤ C) (d : ℝ) :
    Integrable (outcome g d T ∘ rawMap P) P.completion := by
  have : IsFiniteMeasure P.completion := ⟨measure_lt_top P univ⟩
  have hm : Measurable (outcome g d T ∘ rawMap P) :=
    hg.comp (stateOf_meas.comp ((pair_meas false).comp
      ((ht.add_const d).prodMk (rawMap_meas P))))
  exact (integrable_const C).mono' hm.aestronglyMeasurable
    (Eventually.of_forall fun _ => (Real.norm_eq_abs _).le.trans (hb _))

#print axioms CutTime.read_meas
#print axioms outcome_integrable

end NonLocalLib.Application.H5Path
