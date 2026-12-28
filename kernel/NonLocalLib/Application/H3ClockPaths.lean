module

public import NonLocalLib.Application.H3PositiveClock
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# H3 · Positive increments and escape of the clock

Control the probability of paths with a finite ceiling by the lower tail of the unit-time law. No path limit is assumed.
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.H3.Clock

open MeasureTheory Set Filter Topology
open scoped ENNReal
open ProbabilityTheory Real
open NonLocalLib.Kernel InverseClock

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {U : Ω → ℝ → ℝ} {β : ℝ}

namespace Law
variable (c : Law P U β)
include c

omit [IsProbabilityMeasure P] in
theorem rises (s t : ℝ) (hs : 0 ≤ s) (ht : s < t) : ∀ᵐ ω ∂P, U ω s < U ω t := by
  have h : ∀ᵐ ω ∂P, 0 < U ω t-U ω s := by
    apply (c.increments s t hs ht).symm.ae_snd
      (p := fun x => 0 < x) (measurableSet_lt measurable_const measurable_id)
    filter_upwards [c.positive] with ω hω
    exact mul_pos (Real.rpow_pos_of_pos (sub_pos.mpr ht) _) hω
  exact h.mono fun _ hx => sub_pos.mp hx

theorem room (a : ℝ) : ∀ᵐ ω ∂P, ∃ t > 0, a < U ω t := by
  let E (n : ℕ) := {ω | U ω 1 ≤ 1/((n:ℝ)+1)}
  have hm (n : ℕ) : MeasurableSet (E n) := measurableSet_le (c.eval _ zero_le_one) measurable_const
  have hd : Antitone E := by
    intro m n h ω he
    have h' : (m:ℝ)+1 ≤ (n:ℝ)+1 := by exact_mod_cast Nat.add_le_add_right h 1
    exact (show U ω 1 ≤ 1/((n:ℝ)+1) from he).trans (one_div_le_one_div_of_le (by positivity) h')
  have hz : P (⋂ n, E n) = 0 := by
    apply measure_mono_null _ (ae_iff.mp c.positive)
    intro ω e hω
    have hh := ge_of_tendsto' (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
      (fun n => show U ω 1 ≤ 1/((n:ℝ)+1) from mem_iInter.mp e n)
    exact hω.not_ge hh
  have ht := tendsto_measure_iInter_atTop (μ := P) (fun n => (hm n).nullMeasurableSet) hd
    ⟨0,measure_ne_top _ _⟩
  rw [hz] at ht
  rw [ae_iff,← nonpos_iff_eq_zero]
  apply ge_of_tendsto' ht
  intro n
  let k := (n:ℝ)+1
  let u := (|a|+1)*k
  have hk : 0 < k := by unfold k; positivity
  have hu : 1 ≤ u :=
    one_le_mul_of_one_le_of_one_le (by linarith [abs_nonneg a]) (by unfold k; simp)
  have he : u ≤ u^(1/β) := (Real.rpow_one u).symm.trans_le
    (Real.rpow_le_rpow_of_exponent_le hu c.exponent.le)
  have hp := zero_lt_one.trans_le hu
  refine le_trans ?_ (le_trans ((c.at_time hp).measure_mem_eq (show MeasurableSet (Iic a) from measurableSet_Iic)).le ?_)
  · apply measure_mono
    intro ω h
    exact not_lt.mp fun e => h ⟨u,hp,e⟩
  apply measure_mono
  intro ω h
  change u^(1/β) * U ω 1 ≤ a at h
  change U ω 1 ≤ 1/k
  by_contra! e
  have ha := mul_lt_mul_of_pos_left e hp
  have hx : u * (1/k) = |a|+1 := by unfold u; field_simp
  exact (lt_irrefl a) (((le_abs_self a).trans_lt (lt_add_one _)).trans_le
    (hx.ge.trans ((ha.le.trans (mul_le_mul_of_nonneg_right he ((by positivity : 0 < 1/k).trans e).le)).trans h)))

theorem valid : ∀ᵐ ω ∂P, Path (U ω) := by
  have hr : ∀ᵐ ω ∂P, ∀ n : ℕ, ∃ t > 0, (n:ℝ) < U ω t :=
    ae_all_iff.mpr fun n => c.room n
  apply Dependence.valid_paths _ c.rises
  filter_upwards [c.paths,hr] with ω hω hm
  refine ⟨hω.1,hω.2.1,hω.2.2,fun a => ?_⟩
  obtain ⟨n,hn⟩ := exists_nat_gt a
  obtain ⟨t,ht,h⟩ := hm n
  exact ⟨t,ht,hn.trans h⟩

#print axioms valid

end Law

end NonLocalLib.Application.H3.Clock
