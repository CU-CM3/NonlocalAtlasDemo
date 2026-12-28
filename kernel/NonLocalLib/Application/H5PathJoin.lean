module

public import NonLocalLib.Application.H5PathNoJump
public import NonLocalLib.Application.H5PathLawCost
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Measurability

/-!
# H5 · Separating the diagonal from the unique crossing

Meerschaert and Straka, Ann. Probab. 42 (2014), pp. 1705–1708.
DOI 10.1214/13-AOP905.
The pathwise coordinates of Theorem 2.3 are derived at E(t).
On a zero-age observation, quasi-left continuity removes a possible
spatial jump. On positive age the crossing uses the measured mark.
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

abbrev Joint (X : Type*) := X × X × ℝ × ℝ

def joint (t : ℝ) (p : Path X) : Joint X :=
  ((pair true t p).1,(pair false t p).1,(pair true t p).2,(pair false t p).2)

def exactHit (t : ℝ) : Set (Path X) := {p | t ≤ (tip true t p).2}

def jumpTerm (t : ℝ) (f : Joint X → ℝ) : Probe X :=
  fun z => f (crossing t z)

theorem joint_meas (t : ℝ) : Measurable (joint (X:=X) t) :=
  (pair_at true t).fst.prodMk ((pair_at false t).fst.prodMk
    ((pair_at true t).snd.prodMk (pair_at false t).snd))

theorem hit_meas (t : ℝ) : MeasurableSet (exactHit (X:=X) t) :=
  measurableSet_le measurable_const
    ((tip_meas true).comp (measurable_const.prodMk measurable_id)).snd

theorem jumpTerm_meas {f : Joint X → ℝ} (hf : Measurable f) (t : ℝ) :
    Measurable (jumpTerm t f) := by
  apply hf.comp (f:=crossing t)
  unfold crossing
  measurability

omit [ProperSpace X] [MeasurableSpace X] [BorelSpace X] in
theorem Regular.cross (h : Regular p) (t : ℝ) :
    joint t p = crossing t (tip true t p,increment (epoch t p) p) := by
  simp only [joint,pair,tip,h.after,crossing,increment,Prod.fst_sub,Prod.snd_sub,
    Bool.false_eq_true,ite_false,ite_true]
  congr 2
  · exact (add_sub_cancel _ _).symm
  congr 1
  linarith

omit [ProperSpace X] [MeasurableSpace X] [BorelSpace X] in
theorem Regular.diagonal (h : Regular p) (ht : (p 0).2 ≤ t)
    (hc : p ∈ exactHit t) (he : p (epoch t p) = tip true t p) :
    joint t p = ((tip true t p).1,(tip true t p).1,0,0) := by
  have hx : (tip true t p).2 = t := le_antisymm (h.last_le ht) hc
  have hd : tip false t p = tip true t p := (h.after _).trans he
  simp only [joint,pair,hd,hx,Bool.false_eq_true,ite_false,ite_true,sub_self]

omit [ProperSpace X] [MeasurableSpace X] [BorelSpace X] in
theorem Regular.initial (h : Regular p) (hs : (p 0).2 = s) :
    joint s p = ((p 0).1,(p 0).1,0,0) := by
  simp only [joint,pair,h.tip_zero _ hs.ge,hs,Bool.false_eq_true,ite_false,ite_true,sub_self]

end NonLocalLib.Application.H5Path
