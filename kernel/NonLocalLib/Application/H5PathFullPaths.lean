module

public import NonLocalLib.Application.H5PathRightLeft
public import NonLocalLib.Application.H5PathCompleteQuasi
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Measurability

/-!
# H5 · Adaptation of the leading coordinates

Meerschaert and Straka, Ann. Probab. 42 (2014), pp. 1708–1709 and 1715–1717.
DOI 10.1214/13-AOP905.
At a deterministic level both the observed state and the residual
are measurable at the inverse epoch. Taking the full completion of
the operational fields preserves this observation.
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

variable {R : Path X → ℝ} {E : Set (Path X)}

theorem FellerData.leading_adapted (h : FellerData A L J) (z : X × ℝ) (t : ℝ)
    {D : Set (X × ℝ)} (hd : MeasurableSet D) :
    Sees (completedFlow (L z) (J z)) (epoch t) (pair false t ⁻¹' D) := by
  have hu := h.usual z
  have ha := h.adapted z
  have hr := h.regular z
  have he := hu.epoch_stops ha hr t
  have hm : Measurable (epoch (X:=X) t) :=
    epoch_meas.comp (measurable_const.prodMk measurable_id)
  have hg : Measurable (fun y : X × ℝ => (y.1,y.2-t)) :=
    measurable_fst.prodMk (measurable_snd.sub measurable_const)
  have hs := hu.sampled ha hr he hm (hg hd)
  intro u
  exact ⟨_,hs u,EventuallyEqSet.rfl⟩

#print axioms FellerData.leading_adapted

end NonLocalLib.Application.H5Path
