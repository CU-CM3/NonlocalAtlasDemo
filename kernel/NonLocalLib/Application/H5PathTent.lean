module

public import NonLocalLib.Application.H5PathFixedLag
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Measurability

/-!
# H5 · A countable set of separating tests

Meerschaert and Straka, Ann. Probab. 42 (2014), pp. 1701–1702 and 1715–1717.
DOI 10.1214/13-AOP905.
Compact tent functions with centers in a fixed dense sequence
separate the states of the raw process. This allows a single
exceptional null set in the quasi-left continuity argument.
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

variable {W : ℕ → Path X → ℝ≥0}

open TopologicalSpace

def tent (x : X × ℝ) : Phase X := by
  refine ⟨⟨fun y => max (1 - dist y x) 0,by fun_prop⟩,?_⟩
  apply tendsto_const_nhds.congr'
  filter_upwards [(isCompact_closedBall x 1).compl_mem_cocompact] with y hy
  have ht : 1 < dist y x := lt_of_not_ge fun he => hy (Metric.mem_closedBall.mpr he)
  exact (max_eq_right (sub_nonpos.mpr ht.le)).symm

omit [MeasurableSpace X] [BorelSpace X] in
theorem tent_separates {y z : X × ℝ}
    (h : ∀ n, tent (denseSeq (X × ℝ) n) y = tent (denseSeq (X × ℝ) n) z) :
    y = z := by
  have he : (fun a => max (1 - dist y a) 0) = fun a => max (1 - dist z a) 0 :=
    (denseRange_denseSeq (X × ℝ)).equalizer (by fun_prop) (by fun_prop) (funext h)
  by_contra hn
  have ht : max (1 - dist z y) 0 < 1 :=
    max_lt (sub_lt_self 1 (dist_pos.mpr (Ne.symm hn))) zero_lt_one
  have h₀ := congrFun he y
  simp only [dist_self,sub_zero,max_eq_left zero_le_one] at h₀
  exact ht.ne h₀.symm

#print axioms tent_separates

end NonLocalLib.Application.H5Path
