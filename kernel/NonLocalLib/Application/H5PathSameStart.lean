module

public import NonLocalLib.Application.H5PathReload
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Measurability

/-!
# H5 · The two stopped laws have the same initial marginal

Meerschaert and Straka, Ann. Probab. 42 (2014), pp. 1701–1702 and 1715–1717.
DOI 10.1214/13-AOP905.
Both measures see the right sample at the stopping time, even
when the event used to restrict the law has probability zero.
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

omit [ProperSpace X] [BorelSpace X] in
theorem Canonical.first (hc : Canonical A L) (z : X × ℝ) :
    (L z).map (obs 0) = Measure.dirac z := by
  have := (hc.laws z).prob
  rw [Measure.map_congr (show obs 0 =ᵐ[L z] (fun _ => z) from (hc.laws z).initial)]
  simp

theorem Canonical.common_initial (hc : Canonical A L) (hL : Measurable L)
    (hm : Measurable U) (P : Measure (Path X)) :
    (P.map (onward U)).map (obs 0) = (mixed P (reload hL hm)).map (obs 0) := by
  classical
  have ho := (obs_meas (X:=X) 0).comp (onward_meas hm)
  rw [Measure.map_map (obs_meas _) (onward_meas hm)]
  ext D hd
  rw [Measure.map_apply ho hd,Measure.map_apply (obs_meas 0) hd,
    Kernel.comp_apply' _ _ _ ((obs_meas 0) hd),Kernel.const_apply,
    ← lintegral_indicator_one (ho hd)]
  apply lintegral_congr
  intro p
  have he := congrArg (fun M : Measure (X × ℝ) => M D)
    (hc.first (sample false (U p) p))
  simp only [Measure.map_apply (obs_meas _) hd,Measure.dirac_apply' _ hd] at he
  rw [show (reload hL hm p) (obs 0 ⁻¹' D) = D.indicator 1 (sample false (U p) p) from he]
  simp only [indicator,Pi.one_apply]
  exact if_congr (by simp [onward,obs,future]) rfl rfl

#print axioms Canonical.common_initial

end NonLocalLib.Application.H5Path
