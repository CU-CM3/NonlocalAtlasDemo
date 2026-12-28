module

public import NonLocalLib.Application.H5PathHunt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Measurability

/-!
# H5 · Optional times that can be infinite

Meerschaert and Straka, Ann. Probab. 42 (2014), pp. 1701–1702 and 1708–1709.
DOI 10.1214/13-AOP905.
An unbounded optional time takes values in the real line with one additional top element. Capping at a finite level gives a real-valued optional time. Finite cuts recover every path with finite observation time.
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

abbrev Extended (X : Type*) [TopologicalSpace X] := Path X → WithTop ℝ

variable {H : ℝ → Info X} {U : Extended X}

def CutTime (H : ℝ → Info X) (U : Extended X) : Prop :=
  ∀ t : ℝ, MeasurableSet[H t] {p | U p ≤ (t : WithTop ℝ)}

def capAt (t : ℝ) (a : WithTop ℝ) := min (a.untopD t) t
def capTime (U : Extended X) (t : ℝ) := fun p => capAt t (U p)
def readTime (U : Extended X) := fun p => (U p).untopD 0

theorem capAt_le {a : WithTop ℝ} (s t : ℝ) :
    capAt t a ≤ s ↔ a ≤ (s : WithTop ℝ) ∨ t ≤ s := by
  cases a <;> simp [capAt,min_le_iff]

theorem capAt_mono (t : ℝ) : Monotone (capAt t) := by
  intro a b hab
  rcases (capAt_le (a:=b) (capAt t b) t).mp le_rfl with h|h
  · exact (capAt_le _ _).mpr (Or.inl (hab.trans h))
  exact (capAt_le _ _).mpr (Or.inr h)

theorem capAt_eq {a : WithTop ℝ} (h : a ≤ (t : WithTop ℝ)) : capAt t a = a.untopD 0 := by
  cases a
  · simp at h
  simp only [WithTop.coe_le_coe] at h
  exact min_eq_left h

omit [ProperSpace X] [BorelSpace X] [MeasurableSpace X] in
theorem capped_cut (U : Extended X) (s t : ℝ) :
    {p | capTime U t p ≤ s} = if t ≤ s then univ else {p | U p ≤ (s : WithTop ℝ)} := by
  ext p
  by_cases h : t ≤ s <;> simp [capTime,capAt_le,h]

omit [ProperSpace X] [BorelSpace X] [MeasurableSpace X] in
theorem CutTime.finite (h : CutTime H U) (t : ℝ) : Time H (capTime U t) := by
  intro s
  rw [capped_cut]
  split
  · exact @MeasurableSet.univ _ (H s)
  exact h s

theorem finite_level {a : WithTop ℝ} (h : a ≠ ⊤) : ∃ n : ℕ, a ≤ ((n:ℝ) : WithTop ℝ) := by
  cases a
  · exact False.elim (h rfl)
  next b =>
    obtain ⟨n,hn⟩ := exists_nat_ge b
    exact ⟨n,WithTop.coe_le_coe.mpr hn⟩

#print axioms CutTime.finite

end NonLocalLib.Application.H5Path
