module

public import NonLocalLib.Application.H5PathJoin
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Measurability

/-!
# H5 · A full crossing term from raw compensation

Meerschaert and Straka, Ann. Probab. 42 (2014), pp. 1705–1708.
DOI 10.1214/13-AOP905.
The time-dependent kernel and the occupation measure use the same
pre-jump point. The continuous term is left as a separate integral,
so that no pointwise regularity of a density is needed for this step.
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

variable {j : Joint X → ℝ}

theorem law_jump [IsFiniteMeasure P] [SFinite du] [NullSingletonClass du]
    (hr : ∀ᵐ p ∂P, Regular p ∧ (p 0).2 = s) (hst : s ≤ t)
    (hK : Marks K) (hi : SummableMarks P du K) (hc : Compensates P du K univ)
    (hj : Measurable j) (hb : ∀ z, |j z| ≤ C) :
    (∫ p in (exactHit t)ᶜ, j (joint t p) ∂P) =
      ∫ z in {z | z.2 ∈ Icc s t}, sumAt K t (jumpTerm t j) z ∂occupation P du := by
  have hm := jumpTerm_meas hj t
  have h₁ : ∀ z, |jumpTerm t j z| ≤ C := fun _ => hb _
  have he := hc.selected (hr.mono fun _ h₀ => ⟨h₀.1,h₀.2.le.trans hst⟩) hm h₁
  simp only [mem_univ,true_and] at he
  refine Eq.trans ?_ (he.trans (operational hr hK hi _ hm h₁))
  rw [← integral_indicator (hit_meas t).compl]
  apply integral_congr_ae
  filter_upwards [hr] with p hp
  have h : p ∈ (exactHit t)ᶜ ↔ (tip true t p).2 < t := by
    change ¬ t ≤ (tip true t p).2 ↔ _
    exact not_le
  by_cases hx : p ∈ (exactHit t)ᶜ
  · rw [indicator_of_mem hx,ite_eq_left (h.mp hx)]
    exact congrArg j (hp.1.cross t)
  rw [indicator_of_notMem hx,ite_eq_right (mt h.mpr hx)]

theorem law_joint [IsFiniteMeasure P] [SFinite du] [NullSingletonClass du]
    (hr : ∀ᵐ p ∂P, Regular p ∧ (p 0).2 = s) (hst : s ≤ t)
    (hq : Quasi F P) (hu : Usual F P) (ha : Adapted F)
    (hK : Marks K) (hi : SummableMarks P du K) (hc : Compensates P du K univ)
    (hj : Measurable j) (hb : ∀ z, |j z| ≤ C) :
    (∫ p, j (joint t p) ∂P) =
      (∫ p in exactHit t, j ((tip true t p).1,(tip true t p).1,0,0) ∂P) +
      ∫ z in {z | z.2 ∈ Icc s t}, sumAt K t (jumpTerm t j) z ∂occupation P du := by
  have hf : Integrable (fun p => j (joint t p)) P :=
    (integrable_const C).mono' (hj.comp (joint_meas t)).aestronglyMeasurable
      (Eventually.of_forall fun p => (Real.norm_eq_abs _).le.trans (hb _))
  rw [← integral_add_compl (hit_meas t) hf,law_jump hr hst hK hi hc hj hb]
  congr 1
  apply integral_congr_ae
  filter_upwards [ae_restrict_of_ae hr,ae_restrict_mem (hit_meas t),
    ae_restrict_of_ae (hq.no_jump hu ha (hr.mono fun _ h => h.1) t)] with p hp hh hn
  exact congrArg j (hp.1.diagonal (hp.2.le.trans hst) hh (hn hh))

#print axioms law_joint

end NonLocalLib.Application.H5Path
