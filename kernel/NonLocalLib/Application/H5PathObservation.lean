module

public import NonLocalLib.Application.H5PathPrediction
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Measurability

/-!
# H5 · The stopped observation is measurable

Meerschaert and Straka, Ann. Probab. 42 (2014), pp. 1708–1709 and 1715.
DOI 10.1214/13-AOP905.
Truncate the path at u and cap a raw stopping time by u. Right
sampling of this capped pair is measurable in the raw information
at u. This gives a minimal observation at deterministic physical times.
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

def past (u : ℝ≥0) (p : Path X) : Coordinates X := fun v => p (min v u)

def Adapted (F : Flow X) :=
  ∀ u, Measurable[F u] (fun p : Path X => p u)

variable {U : Path X → ℝ≥0}

omit [ProperSpace X] [BorelSpace X] in
theorem Usual.past_meas (hu : Usual F P) (ha : Adapted F) (u : ℝ≥0) :
    Measurable[F u] (past (X:=X) u) :=
  by
    let : Info X := F u
    exact Measurable.of_eval fun _ => (ha _).mono (hu.increasing (min_le_right _ _)) le_rfl

omit [ProperSpace X] [BorelSpace X] in
theorem Usual.cap (hu : Usual F P) (h : Stopping F U) (u : ℝ≥0) :
    Measurable[F u] (fun p => min (U p) u) := by
  apply measurable_of_Iic
  intro v
  rcases le_total u v with hv|hv
  · have he : (fun p => min (U p) u) ⁻¹' Iic v = univ :=
      eq_univ_of_forall fun p => (min_le_right _ _).trans hv
    rw [he]
    exact MeasurableSet.univ
  rcases hv.eq_or_lt with hv|hv
  · subst v
    have he : (fun p => min (U p) u) ⁻¹' Iic u = univ := eq_univ_of_forall fun _ => min_le_right _ _
    rw [he]
    exact MeasurableSet.univ
  have he : (fun p => min (U p) u) ⁻¹' Iic v = {p | U p ≤ v} := by
    ext p
    simp [min_le_iff,hv.not_ge]
  rw [he]
  exact hu.increasing hv.le _ (h v)

omit [ProperSpace X] [MeasurableSpace X] [BorelSpace X] in
theorem Regular.capped (h : Regular p) (hw : w ≤ u) :
    sample false (min w u) (past u p) = p w := by
  rw [min_eq_left hw]
  rcases hw.eq_or_lt with he|he
  · subst w
    unfold sample
    have eq : (fun n => past u p (timeAt false n u)) = fun _ : ℕ => p u := by
      funext n
      have ht : u < timeAt false n u ∧ timeAt false n u < u + delta n := time_bounds false n u
      rw [past,min_eq_right ht.1.le]
    rw [eq]
    exact Tendsto.limUnder_eq tendsto_const_nhds
  apply Tendsto.limUnder_eq
  refine ((h.right w).comp (from_right w)).congr' ?_
  filter_upwards [(tendsto_nhdsWithin_iff.mp (from_right w)).1.eventually (Iio_mem_nhds he)]
    with n hn
  simp only [past,min_eq_left (le_of_lt hn),Function.comp_apply]

theorem Usual.sampled (hu : Usual F P) (ha : Adapted F)
    (hr : ∀ᵐ p ∂P, Regular p) (h : Stopping F U)
    (hU : Measurable U) {C : Set (X × ℝ)} (hc : MeasurableSet C) :
    Sees F U ((fun p => sample false (U p) p) ⁻¹' C) := by
  intro u
  have hg : Measurable[F u] (fun p => sample false (min (U p) u) (past u p)) :=
    (coordinate_sample_meas false).comp ((hu.cap h u).prodMk (hu.past_meas ha u))
  have hq : Measurable (fun p => sample false (U p) p) :=
    (sample_meas false).comp (hU.prodMk measurable_id)
  apply hu.null _ _ _ ((hg hc).inter (h u)) ((hq hc).inter (hu.ambient _ _ (h u)))
  filter_upwards [hr] with p hp
  simp only [mem_inter_iff,mem_preimage,mem_ofPred_eq,hp.after]
  exact and_congr_left fun hx => by rw [hp.capped hx]

theorem Usual.deterministic (hu : Usual F P) (ha : Adapted F)
    (hr : ∀ᵐ p ∂P, Regular p) (s : ℝ) :
    ∃ m, Observed F (fun _ => s) m := by
  have hep (t : ℝ) : Measurable (epoch (X:=X) t) :=
    epoch_meas.comp (measurable_const.prodMk measurable_id)
  have hs (t : ℝ) : Stopping F (epoch (X:=X) t) := by
    intro u
    apply hu.null _ _ _ (measurableSet_le measurable_const (ha u).snd)
      (measurableSet_le (hep t) measurable_const)
    filter_upwards [hr] with p hp
    exact hp.epoch_le.symm
  have ht : Measurable (tip (X:=X) false s) :=
    (tip_meas false).comp (measurable_const.prodMk measurable_id)
  refine ⟨_,ht.comap_le,measurable_const,Measurable.of_comap_le le_rfl,?_⟩
  rintro B ⟨C,hc,rfl⟩ t u
  by_cases hst : s ≤ t
  · have hb := hu.sampled ha hr (hs s) (hep s) hc u
    have hm : MeasurableSet (tip (X:=X) false s ⁻¹' C) := ht hc
    apply hu.null _ _ _ (hb.inter (hs t u))
      ((hm.inter (MeasurableSet.const _)).inter (hu.ambient _ _ (hs t u)))
    filter_upwards [hr] with p hp
    simp only [mem_inter_iff,mem_preimage,mem_ofPred_eq,tip,hst,and_true]
    exact ⟨fun r => ⟨r.1.1,r.2⟩,fun r => ⟨⟨r.1,(hp.mono hst).trans r.2⟩,r.2⟩⟩
  simp [hst]

#print axioms Usual.deterministic

end NonLocalLib.Application.H5Path
