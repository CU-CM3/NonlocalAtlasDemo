module

public import NonLocalLib.Application.H5PathCrossing
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Measurability

/-!
# H5 · Restart of the raw path and its inverse

Meerschaert and Straka, Ann. Probab. 42 (2014), pp. 1716–1717 and 1720.
DOI 10.1214/13-AOP905.
The first passage of a shifted operational path has the same
absolute endpoint, with the initial instant subtracted as in (A.3).
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.H5Path
open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal

variable {X : Type*} [NormedAddCommGroup X] [ProperSpace X]
    [MeasurableSpace X] [BorelSpace X] {c t s r a v : ℝ} {x : X}
    {z : X × ℝ} {u w : ℝ≥0}

variable {P Q : Measure (Path X)} {A : Action (Phase X)} {L : Family X}
    {I : Finset ℝ≥0} {D : ℝ≥0 → Set (X × ℝ)}

variable {p : Path X} {q : ℝ}

def future (u : ℝ≥0) (p : Path X) : Path X := by
  have he : (fun v => sample false (u+v) p) = fun v => p (u+v) :=
    funext fun _ => ((p.property.right _).comp (from_right _)).limUnder_eq
  refine ⟨fun v => sample false (u+v) p,?_⟩
  rw [he]
  constructor
  · intro v
    refine (p.property.right (u+v)).comp (f:=fun a => u+a) ?_
    exact tendsto_nhdsWithin_iff.mpr
      ⟨(tendsto_id.mono_left nhdsWithin_le_nhds).const_add _,
        (show ∀ᶠ a in 𝓝[>] v, u+v < u+a from
          Eventually.mono self_mem_nhdsWithin fun _ ha => add_lt_add_right ha u)⟩
  intro v hv
  obtain ⟨z,hz⟩ := p.property.left (u+v) (lt_of_lt_of_le hv le_add_self)
  refine ⟨z,hz.comp (f:=fun a => u+a) ?_⟩
  exact tendsto_nhdsWithin_iff.mpr
    ⟨(tendsto_id.mono_left nhdsWithin_le_nhds).const_add _,
      (show ∀ᶠ a in 𝓝[<] v, u+a < u+v from
        Eventually.mono self_mem_nhdsWithin fun _ ha => add_lt_add_right ha u)⟩

theorem future_meas : Measurable (fun z : ℝ≥0 × Path X => future z.1 z.2) :=
  measurable_paths fun _ =>
    (sample_meas false).comp ((measurable_fst.add measurable_const).prodMk measurable_snd)

omit [ProperSpace X] [MeasurableSpace X] [BorelSpace X] in
theorem Regular.future_apply (h : Regular p) (u v : ℝ≥0) :
    future u p v = p (u+v) := h.after _

omit [ProperSpace X] [MeasurableSpace X] [BorelSpace X] in
theorem Regular.future_clock (h : Regular p) (u : ℝ≥0) : Clock (future u p) := by
  constructor
  · intro a b hab
    simp only [h.future_apply]
    exact h.strict (add_lt_add_right hab u)
  intro t
  obtain ⟨v,hv⟩ := h.unbounded t
  exact ⟨v,by rw [h.future_apply]; exact hv.trans_le (h.strict.monotone (le_add_self))⟩

omit [ProperSpace X] [MeasurableSpace X] [BorelSpace X] in
theorem Regular.epoch_future (h : Regular p) (hu : u ≤ epoch t p) :
    u + epoch t (future u p) = epoch t p := by
  have g := h.future_clock u
  apply le_antisymm
  · by_contra! he
    obtain ⟨v,hv,hv'⟩ := exists_between he
    have ha : u ≤ v := hu.trans hv.le
    have hb : v - u < epoch t (future u p) := by
      exact (add_lt_add_iff_left u).mp (by rw [add_tsub_cancel_of_le ha]; exact hv')
    have hs := g.before_lt hb
    rw [h.future_apply,add_tsub_cancel_of_le ha] at hs
    exact hs.not_ge (h.after_lt hv).le
  by_contra! he
  obtain ⟨v,hv,hv'⟩ := exists_between he
  have ha : u ≤ v := le_self_add.trans hv.le
  have hb : epoch t (future u p) < v - u := by
    exact (add_lt_add_iff_left u).mp (by rw [add_tsub_cancel_of_le ha]; exact hv)
  have hs := g.after_lt hb
  rw [h.future_apply,add_tsub_cancel_of_le ha] at hs
  exact hs.not_ge (h.before_lt hv').le

omit [ProperSpace X] [MeasurableSpace X] [BorelSpace X] in
theorem Regular.future_after (h : Regular p) (u v : ℝ≥0) :
    sample false v (future u p) = p (u+v) := by
  have hv : Tendsto (fun n => u + timeAt false n v) atTop (𝓝[>] (u+v)) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨(tendsto_nhdsWithin_iff.mp (from_right v)).1.const_add u,?_⟩
    exact (from_right v).eventually self_mem_nhdsWithin |>.mono
      fun _ hi => add_lt_add_right hi u
  simp only [sample,h.future_apply]
  exact ((h.right _).comp hv).limUnder_eq

omit [ProperSpace X] [MeasurableSpace X] [BorelSpace X] in
theorem Regular.future_before (h : Regular p) (u v : ℝ≥0) (hv : 0 < v) :
    sample true v (future u p) = sample true (u+v) p := by
  have ht : Tendsto (fun n => u + timeAt true n v) atTop (𝓝[<] (u+v)) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨(tendsto_nhdsWithin_iff.mp (from_left hv)).1.const_add u,?_⟩
    exact (from_left hv).eventually self_mem_nhdsWithin |>.mono
      fun _ hi => add_lt_add_right hi u
  unfold sample at *
  simp only [h.future_apply]
  exact ((h.before (add_pos_of_nonneg_of_pos zero_le hv)).comp ht).limUnder_eq

omit [ProperSpace X] [MeasurableSpace X] [BorelSpace X] in
theorem Regular.keep_leading (h : Regular p) (hu : u ≤ epoch t p) :
    pair false t (future u p) = pair false t p := by
  simp only [pair,tip,h.future_after,h.epoch_future hu,h.after]

omit [ProperSpace X] [MeasurableSpace X] [BorelSpace X] in
theorem Regular.keep_lagging (h : Regular p) (hu : u < epoch t p) :
    pair true t (future u p) = pair true t p := by
  have he := h.epoch_future hu.le
  have hp : 0 < epoch t (future u p) := by
    by_contra! hh
    rw [show epoch t (future u p) = 0 from le_antisymm hh zero_le,add_zero] at he
    exact hu.ne he
  simp only [pair,tip,h.future_before _ _ hp,he]

#print axioms Regular.keep_leading
#print axioms Regular.keep_lagging

end NonLocalLib.Application.H5Path
