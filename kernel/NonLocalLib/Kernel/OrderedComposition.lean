module

public import NonLocalLib.Kernel.TimeMatching
import Mathlib.Tactic.Linarith

/-!
# Path regularity of two types of time change

A continuous monotone clock may have plateaus. A counting clock may
skip values. Both compositions below have left limits and are right
continuous, with no strict monotonicity hypothesis.
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Kernel.Skorokhod

open MeasureTheory Set Filter Topology
open scoped RealInnerProductSpace ENNReal

variable {E : Type*} [MetricSpace E] {x y : ℝ → E} {s t : ℕ → ℝ}
    {n : ℕ} {a b c d h T ε δ : ℝ}

theorem composed {N : ℝ → ℝ} (hx : IsCadlag x) (hn : Monotone N) (hc : Continuous N) :
    IsCadlag (fun t => x (N t)) := by
  constructor
  · intro t
    exact (continuousWithinAt_Ioi_iff_Ici.mp (hx.isRightContinuous (N t))).comp
      hc.continuousAt.continuousWithinAt (fun v hv => hn (le_of_lt hv))
  intro t
  by_cases hh : ∃ v < t, N v = N t
  · obtain ⟨v,hv,he⟩ := hh
    refine ⟨x (N t),tendsto_const_nhds.congr' ?_⟩
    filter_upwards [Ioo_mem_nhdsLT hv] with u hu
    exact congrArg x (le_antisymm (he.symm.trans_le (hn hu.1.le)) (hn hu.2.le))
  obtain ⟨l,hl⟩ := hx.tendsto_nhdsLT (N t)
  refine ⟨l,hl.comp (tendsto_nhdsWithin_iff.mpr ⟨(hc.tendsto t).mono_left nhdsWithin_le_nhds,?_⟩)⟩
  filter_upwards [self_mem_nhdsWithin] with u hu
  exact lt_of_le_of_ne (hn (le_of_lt hu)) (fun e => hh ⟨u,hu,e⟩)

theorem counted {N : ℝ → ℕ} (hn : Monotone N)
    (hp : ∀ t, ∃ b > t, ∀ v ∈ Ioo t b, N v = N t) (f : ℕ → E) :
    IsCadlag (fun t => f (N t)) := by
  constructor
  · intro t
    obtain ⟨b,hb,he⟩ := hp t
    apply tendsto_const_nhds.congr'
    filter_upwards [Ioo_mem_nhdsGT hb] with v hv
    exact congrArg f (he v hv).symm
  intro t
  let S := N '' Iio t
  have hS : S.Nonempty := ⟨_,t-1,by exact sub_lt_self _ one_pos,rfl⟩
  have hb : BddAbove S := by
    refine ⟨N t,?_⟩
    rintro _ ⟨v,hv,rfl⟩
    exact hn (le_of_lt hv)
  obtain ⟨u,hu,he⟩ := Nat.sSup_mem hS hb
  refine ⟨f (sSup S),tendsto_const_nhds.congr' ?_⟩
  filter_upwards [Ioo_mem_nhdsLT hu] with v hv
  exact congrArg f (le_antisymm (he.symm.trans_le (hn hv.1.le))
    (le_csSup hb ⟨v,hv.2,rfl⟩))

#print axioms composed
#print axioms counted

end NonLocalLib.Kernel.Skorokhod
