module

public import NonLocalLib.Application.H5PathInferJump
public import NonLocalLib.Application.H5PathJoin
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Measurability

/-!
# H5 · The conditional mark law on the entire observation space

Meerschaert and Straka, Ann. Probab. 42 (2014), pp. 1717–1720.
DOI 10.1214/13-AOP905.
Combine the positive-age compensation calculation with quasi-left
continuity at age zero. No assumption rules out waiting-time atoms.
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

theorem atJump_meas (s : ℝ) (hg : Measurable g) (hr : ∀ᵐ p ∂P, Regular p) :
    AEStronglyMeasurable (atJump s g) P := by
  have hp : Measurable (tip (X:=X) true s) :=
    (tip_meas _).comp (measurable_const.prodMk measurable_id)
  have he : Measurable (epoch (X:=X) s) :=
    epoch_meas.comp (measurable_const.prodMk measurable_id)
  have hh : Measurable (fun p : Path X => sample false (epoch s p) p) :=
    (sample_meas false).comp (he.prodMk measurable_id)
  have hz : Measurable (fun p : Path X => g (tip true s p,
      sample false (epoch s p) p - tip true s p)) :=
    hg.comp (hp.prodMk (hh.sub hp))
  refine hz.aestronglyMeasurable.congr ?_
  filter_upwards [hr] with p h
  rw [h.after]
  rfl

theorem RawJumps.law (h : RawJumps F P du K) [IsFiniteMeasure P]
    (hK : Marks K) (hq : Quasi F P) (hu : Usual F P) (ha : Adapted F)
    (hp : ∀ᵐ p ∂P, Regular p ∧ (p 0).2 ≤ s) (hg : Measurable g)
    (hb : ∀ z, |g z| ≤ C) (hB : MeasurableSet[early F (epoch s)] B) :
    (∫ p in B, atJump s g p ∂P) = ∫ p in B, inferMark K s g (tip true s p) ∂P := by
  have hr := hp.mono fun _ h => h.1
  have hs := hu.epoch_stops ha hr s
  have hm : MeasurableSet B := (hu.before_stop hs _ hB).1
  have he := h.pending_equal hK hp hg hb hm hB
  have hz := hq.no_jump hu ha hr s
  have hm' : Measurable (fun p => inferMark K s g (tip true s p)) := (hK.meas_infer s hg).comp
    ((tip_meas true).comp (measurable_const.prodMk measurable_id))
  have hg' : AEStronglyMeasurable (atJump s g) P := by
    exact atJump_meas s hg hr
  have hi : Integrable (atJump s g) P := (integrable_const C).mono' hg'
    (Eventually.of_forall fun p => (Real.norm_eq_abs _).le.trans (hb _))
  have hj : Integrable (fun p => inferMark K s g (tip true s p)) P :=
    (integrable_const C).mono' hm'.aestronglyMeasurable
      (Eventually.of_forall fun _ => (Real.norm_eq_abs _).le.trans (hK.infer_bound hb _ _))
  have hd : B \ pending s B ⊆ exactHit s := by
    rintro p ⟨hp',hh⟩
    change s ≤ (tip true s p).2
    exact le_of_not_gt fun ht => hh ⟨hp',ht⟩
  have eq : (∫ p in B \ pending s B, atJump s g p ∂P) =
      ∫ p in B \ pending s B, inferMark K s g (tip true s p) ∂P := by
    apply integral_congr_ae
    filter_upwards [ae_restrict_of_ae hz,ae_restrict_mem (hm.diff (pending_meas s hm))]
      with p hp' hh
    have ht : s ≤ (tip true s p).2 := hd hh
    have hj' : increment (epoch s p) p = 0 := sub_eq_zero.mpr (hp' ht)
    rw [atJump,hj',inferMark,ite_eq_right ht.not_gt]
  rw [setIntegral_sdiff (pending_meas s hm) hi.integrableOn inter_subset_left,
    setIntegral_sdiff (pending_meas s hm) hj.integrableOn inter_subset_left,he] at eq
  exact sub_left_inj.mp eq

#print axioms RawJumps.law

end NonLocalLib.Application.H5Path
