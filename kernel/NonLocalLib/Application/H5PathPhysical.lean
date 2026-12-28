module

public import NonLocalLib.Application.H5PathBefore
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Measurability

/-!
# H5 · The full time-changed stopped information

Meerschaert and Straka, Ann. Probab. 42 (2014), pp. 1709 and 1715–1717.
DOI 10.1214/13-AOP905.
Physical stopped events are defined by intersections with time cuts,
without a separate ambient measurability requirement. Cofinality of
finite cuts recovers that measurability and that of the stopping time.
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


@[instance_reducible]
def physical (F : Flow X) (T : Path X → ℝ) (h : Optional F T) : Info X where
  MeasurableSet' B := Known F T B
  measurableSet_empty := fun _ _ => by simp
  measurableSet_compl B hb := by
    intro t u
    have he : (Bᶜ ∩ {p | T p ≤ t}) ∩ {p | epoch t p ≤ u} =
        ((univ ∩ {p | T p ≤ t}) ∩ {p | epoch t p ≤ u}) \
          ((B ∩ {p | T p ≤ t}) ∩ {p | epoch t p ≤ u}) := by
      ext p
      simp only [mem_compl_iff,mem_inter_iff,Set.mem_sdiff,mem_univ]
      tauto
    rw [he]
    exact (h t u).diff (hb t u)
  measurableSet_iUnion f hf := by
    intro t u
    rw [iUnion_inter,iUnion_inter]
    exact MeasurableSet.iUnion fun i => hf i t u

omit [ProperSpace X] [BorelSpace X] in
theorem Known.cuts (h : Known F T B) (hu : Usual F P) (t : ℝ) :
    MeasurableSet (B ∩ {p | T p ≤ t}) := by
  have he : B ∩ {p | T p ≤ t} =
      ⋃ n : ℕ, (B ∩ {p | T p ≤ t}) ∩ {p | epoch t p ≤ n} := by
    ext p
    simp only [mem_iUnion,mem_inter_iff,mem_ofPred_eq]
    exact ⟨fun hp => let ⟨n,hn⟩ := exists_nat_ge (epoch t p); ⟨n,hp,hn⟩,
      fun ⟨_,hb,_⟩ => hb⟩
  rw [he]
  exact MeasurableSet.iUnion fun n => hu.ambient _ _ (h t n)

omit [ProperSpace X] [BorelSpace X] in
theorem Known.ambient (h : Known F T B) (hu : Usual F P) : MeasurableSet B := by
  have he : B = ⋃ n : ℕ, B ∩ {p | T p ≤ n} := by
    ext p
    simp only [mem_iUnion,mem_inter_iff,mem_ofPred_eq]
    exact ⟨fun hp => let ⟨n,hn⟩ := exists_nat_ge (T p); ⟨n,hp,hn⟩,
      fun ⟨_,hb,_⟩ => hb⟩
  rw [he]
  exact MeasurableSet.iUnion fun n => h.cuts hu n

omit [ProperSpace X] [BorelSpace X] in
theorem Optional.ambient (h : Optional F T) (hu : Usual F P) : Measurable T := by
  apply measurable_of_Iic
  intro t
  change MeasurableSet {p | T p ≤ t}
  simpa only [univ_inter] using Known.cuts h hu t

#print axioms Optional.ambient

end NonLocalLib.Application.H5Path
