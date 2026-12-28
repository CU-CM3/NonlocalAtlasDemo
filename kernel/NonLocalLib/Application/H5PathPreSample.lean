module

public import NonLocalLib.Application.H5PathBefore
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Measurability

/-!
# H5 · Measurability of the actual pre-jump state

Meerschaert and Straka, Ann. Probab. 42 (2014), pp. 1709 and 1718.
DOI 10.1214/13-AOP905.
Truncate all coordinates outside [0,U) except the initial value.
The past so obtained is F(U−)-measurable, and sampling its left
limit gives the original left limit at U.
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

open Classical
variable {Z : Indicator X} {g : Probe X} {K : JumpLaw X} {du : Measure ℝ≥0}

variable {U : Path X → ℝ≥0}

def previous (U : Path X → ℝ≥0) (p : Path X) : Coordinates X :=
  fun u => if u = 0 ∨ u < U p then p u else 0

omit [ProperSpace X] [BorelSpace X] in
theorem Adapted.previous_meas (h : Adapted F) (U : Path X → ℝ≥0) :
    Measurable[early F U] (previous U) := by
  let : Info X := early F U
  apply Measurable.of_eval
  intro u
  by_cases hz : u = 0
  · subst u
    have he : (fun p => previous U p 0) = fun p => p 0 := by
      funext p
      simp [previous]
    rw [he]
    intro B hB
    exact MeasurableSpace.measurableSet_generateFrom (Or.inl (h 0 hB))
  intro B hB
  let D := {p | u < U p}
  let E := (fun p : Path X => p u) ⁻¹' B
  have he : (fun p => previous U p u) ⁻¹' B =
      (E ∩ D) ∪ (Dᶜ ∩ {p : Path X | (0 : X × ℝ) ∈ B}) := by
    ext p
    by_cases hp : u < U p <;> simp [previous,hz,D,E,hp]
  rw [he]
  have hm : MeasurableSet[early F U] (E ∩ D) :=
    MeasurableSpace.measurableSet_generateFrom (Or.inr ⟨u,E,h u hB,rfl⟩)
  have hd : MeasurableSet[early F U] D := early_level F U (measurableSet_Ioi (a:=u))
  exact hm.union (hd.compl.inter (MeasurableSet.const _))

omit [ProperSpace X] [MeasurableSpace X] [BorelSpace X] in
theorem previous_sample (U : Path X → ℝ≥0) (p : Path X) :
    sample true (U p) (previous U p) = sample true (U p) p := by
  unfold sample
  congr 1
  funext n
  rw [previous,ite_eq_left]
  rcases eq_zero_or_pos (U p) with he|he
  · exact Or.inl (by rw [he,time_zero])
  exact Or.inr (show _ ∧ timeAt true n (U p) < U p from
    Or.resolve_left (time_bounds true n (U p)) he.ne').2

theorem Adapted.before_meas (h : Adapted F) (U : Path X → ℝ≥0) :
    Measurable[early F U] (fun p => sample true (U p) p) := by
  have he : (fun p => sample true (U p) p) =
      fun p => sample true (U p) (previous U p) :=
    funext fun p => (previous_sample U p).symm
  rw [he]
  exact (coordinate_sample_meas true).comp ((early_level F U).prodMk (h.previous_meas U))

#print axioms Adapted.before_meas

end NonLocalLib.Application.H5Path
