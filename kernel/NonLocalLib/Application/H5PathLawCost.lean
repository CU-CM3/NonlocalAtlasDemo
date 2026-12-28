module

public import NonLocalLib.Application.H5PathOccupation
public import NonLocalLib.Application.H5PathJumpKernel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Measurability

/-!
# H5 · Reduction of the cost to the mean occupation measure

Meerschaert and Straka, Ann. Probab. 42 (2014), pp. 1704–1706 and 1708.
DOI 10.1214/13-AOP905.
Use the pushforward of operational time and (2.11). The cost of an
individual crossing is bounded. Absolute integrability in the raw
compensator is recorded separately from the compensation equality.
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

variable {T : Path X → ℝ} {B : Set (Path X)}
    {p : Path X} {d : ℝ}

open Classical
variable {Z : Indicator X} {g : Probe X} {K : JumpLaw X} {du : Measure ℝ≥0}

def SummableMarks (P : Measure (Path X)) (du : Measure ℝ≥0) (K : JumpLaw X) :=
  ∀ g : Probe X, Measurable g → (∃ C, ∀ z, |g z| ≤ C) →
    (∀ᵐ p ∂P, ∃ v, ∀ u, u ≠ v → charge univ g p u = 0) →
      Integrable (fun z => spend univ K g z.1 z.2) (P.prod du)

theorem operational [SFinite P] [SFinite du] [NullSingletonClass du]
    (hr : ∀ᵐ p ∂P, Regular p ∧ (p 0).2 = s)
    (hK : Marks K) (hi : SummableMarks P du K) (t : ℝ)
    (hg : Measurable g) (hb : ∀ z, |g z| ≤ C) :
    (∫ p, ∫ u, if (sample true u p).2 < t then
        sumAt K t g (sample true u p) else 0 ∂du ∂P) =
      ∫ z in {z | z.2 ∈ Icc s t}, sumAt K t g z ∂occupation P du := by
  have hc := (abs_nonneg _).trans (hb (0,0))
  have hj := hi _ (gated_meas t hg) ⟨C,gated_bound t hc hb⟩
    (hr.mono fun p hp => ⟨epoch t p,fun _ => hp.1.elsewhere _ _⟩)
  simp only [spend_eq,mem_univ,true_and] at hj
  let B := {z : X × ℝ | z.2 ∈ Icc s t}
  have hm : MeasurableSet B := measurable_snd measurableSet_Icc
  have he : (∫ p, ∫ u, if (sample true u p).2 < t then
        sumAt K t g (sample true u p) else 0 ∂du ∂P) =
      ∫ w, if (pre w).2 < t then sumAt K t g (pre w) else 0 ∂(P.prod du) :=
    (integral_prod _ hj).symm
  rw [he,← integral_indicator hm,occupation,
    integral_map pre_meas.aemeasurable ((hK.meas_sum t hg).indicator hm).aestronglyMeasurable]
  have ht : ∀ᵐ z ∂(P.prod du), (pre z).2 ≠ t := by
    have h0 := occupation_null (du:=du) (hr.mono fun _ h => h.1) t
    rw [occupation,Measure.map_apply pre_meas
      (show MeasurableSet {z : X × ℝ | z.2 = t} from
        measurable_snd (measurableSet_singleton _))] at h0
    rw [ae_iff]
    simpa only [preimage_ofPred_eq,ne_eq,not_not] using h0
  apply integral_congr_ae
  filter_upwards [ht,Measure.quasiMeasurePreserving_fst.ae hr] with w hw hp
  have hl : s ≤ (pre w).2 := hp.2 ▸ hp.1.left_ge w.2
  by_cases hx : (pre w).2 < t
  · rw [ite_eq_left hx,indicator_of_mem (show pre w ∈ B from ⟨hl,hx.le⟩)]
  rw [ite_eq_right hx,indicator_of_notMem (show pre w ∉ B from
    fun h₀ => hx (h₀.2.lt_of_ne hw))]

#print axioms operational

end NonLocalLib.Application.H5Path
