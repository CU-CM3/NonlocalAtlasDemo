module

public import NonLocalLib.Kernel.GraphTraversal
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Continuity across the inserted intervals

Inside a fiber this is linear interpolation. Earlier and later
calendar times can approach that fiber only at its left and right
ends respectively. This remains true with dense jump times.
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Kernel.Skorokhod

open MeasureTheory Set Filter Topology
open scoped RealInnerProductSpace ENNReal
open Function

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {x y : ℝ → E} {s t : ℕ → ℝ}
    {n : ℕ} {a b c d h T ε δ : ℝ}

variable {p q r v u : ℝ}

namespace Stretch

variable (z : Stretch)

theorem arrive (hp : 0 ≤ p) :
    ∀ᶠ q in 𝓝 p, z.time q < z.time p → p = z.lo (z.time p) := by
  rcases (z.here hp).1.eq_or_lt with h|h
  · exact Eventually.of_forall fun _ _ => h.symm
  have hn := z.time_nn hp
  have hl := (z.fiber _ hn _ (z.nn _ hn)).mpr ⟨le_rfl,z.order _ hn⟩
  filter_upwards [lt_mem_nhds h] with q hq
  exact fun he => (he.not_ge (hl.symm.trans_le (z.mono hq.le))).elim

theorem leave (hp : 0 ≤ p) :
    ∀ᶠ q in 𝓝 p, z.time p < z.time q → p = z.hi (z.time p) := by
  rcases (z.here hp).2.eq_or_lt with h|h
  · exact Eventually.of_forall fun _ _ => h
  have hn := z.time_nn hp
  have hh := (z.fiber _ hn _ ((z.nn _ hn).trans (z.order _ hn))).mpr ⟨z.order _ hn,le_rfl⟩
  filter_upwards [gt_mem_nhds h] with q hq
  exact fun he => (he.not_ge ((z.mono hq.le).trans_eq hh)).elim

theorem continuous_lift (hx : IsCadlag x) (hc : z.Covers x) :
    ContinuousOn (z.lift x) (Ici (0:ℝ)) := by
  intro p hp
  let u := z.time p
  have hu := z.time_nn hp
  apply Metric.tendsto_nhds.mpr
  intro ε he
  have hl : ∀ᶠ v in 𝓝 u, v < u → 0 ≤ v →
      ∀ r ∈ Icc (0:ℝ) 1, dist (node x v r) (before x u) < ε := by
    rcases hu.eq_or_lt with h|h
    · exact Eventually.of_forall fun _ hv hn => (hv.not_ge (h.symm.trans_le hn)).elim
    filter_upwards [eventually_nhdsWithin_iff.mp (left_node hx h he)] with v hv
    exact fun hv' _ => hv hv'
  have hr := eventually_nhdsWithin_iff.mp (right_node hx hu he)
  have hm : Continuous (fun s => node x u (z.fraction u s)) := by
    unfold node line fraction
    exact (continuous_const.sub ((continuous_id.sub continuous_const).div_const _)).smul
      continuous_const |>.add (((continuous_id.sub continuous_const).div_const _).smul continuous_const)
  have ht := (z.continuous.tendsto p).mono_left
    (nhdsWithin_le_nhds (a := p) (s := Ici (0:ℝ)))
  filter_upwards [ht.eventually hl,ht.eventually hr,
    (z.arrive hp).filter_mono nhdsWithin_le_nhds,(z.leave hp).filter_mono nhdsWithin_le_nhds,
    (Metric.tendsto_nhds.mp (hm.tendsto p) ε he).filter_mono nhdsWithin_le_nhds,
    self_mem_nhdsWithin] with q l r a b m hq
  rcases lt_trichotomy (z.time q) (z.time p) with h|h|h
  · change dist (z.lift x q) (node x u (z.fraction u p)) < ε
    rw [z.first _ (a h)]
    exact l h (z.time_nn hq) _ (z.part_mem hq)
  · rw [lift,part,h]
    exact m
  change dist (z.lift x q) (node x u (z.fraction u p)) < ε
  rw [z.last hc hu _ (b h)]
  exact r h _ (z.part_mem hq)

#print axioms continuous_lift
end Stretch

end NonLocalLib.Kernel.Skorokhod
