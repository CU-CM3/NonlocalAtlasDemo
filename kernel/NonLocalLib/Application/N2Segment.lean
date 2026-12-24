module

public import NonLocalLib.Application.N2Mollification
public import NonLocalLib.Application.N2Conforming
public import Mathlib.Geometry.Manifold.PartitionOfUnity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section

open NonLocalLib.Kernel MeasureTheory Filter Set Topology Module Metric
open scoped RealInnerProductSpace ContDiff NNReal Classical

namespace NonLocalLib.Application.N2
open Isotropic BondScale SourceForm

open NonLocalLib.Application.C10.Average
open NonLocalLib.Application.C10 (Space)
variable {n : ℕ}
local notation "R" => Space n
local notation "Y" => Lp ℝ 2 (volume : Measure (Space n))

variable {Ω K : Set (Space n)} {u : Space n → ℝ}
    {d : Fin (finrank ℝ (Space n)) → Space n → ℝ}

/-- The local segment condition. Every boundary point has a neighborhood
on which all sufficiently short displacements along one direction send
the closure into the domain. No trace or extension theorem is assumed. -/
def SegmentDomain (Ω : Set R) : Prop :=
  ∀ x ∈ frontier Ω, ∃ V : Set R, IsOpen V ∧ x ∈ V ∧ ∃ a : R,
    ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ y ∈ V ∩ closure Ω, y + t • a ∈ Ω

def Patch (Ω V : Set R) : Prop :=
  ∀ K : Set R, IsCompact K → K ⊆ V ∩ closure Ω →
    ∀ (u : R → ℝ) (d : Fin (finrank ℝ R) → R → ℝ),
      ∀ h : WeakJet u d, Function.support u ⊆ K → h.pair ∈ dirichlet Ω

/-- Glue two neighborhoods by a compactly supported smooth cutoff that
equals one on a neighborhood of the part missed by the first patch. -/
theorem patch_union {V W : Set R} (v : IsOpen V) (w : IsOpen W)
    (a : Patch Ω V) (b : Patch Ω W) : Patch Ω (V ∪ W) := by
  intro K c sub u d h supp
  have p : K \ V ⊆ W := fun x hx => (sub hx.1).1.resolve_left hx.2
  obtain ⟨A, oA, inA, ca, kc⟩ :=
    exists_open_between_and_isCompact_closure (c.diff v) w p
  obtain ⟨B, oB, inB, cb, kb⟩ := exists_open_between_and_isCompact_closure kc w ca
  obtain ⟨χ, smooth, _, eq, one⟩ :=
    exists_contDiff_support_eq_eq_one_iff (n := ⊤) oB isClosed_closure inB
  have hx : tsupport χ = closure B := congrArg closure eq
  have χt : Interior univ χ := ⟨smooth, by unfold HasCompactSupport; rw [hx]; exact kb, subset_univ _⟩
  have loc := h.cutoff χt
  have right : loc.pair ∈ dirichlet Ω := by
    apply b (K ∩ closure B) (c.inter_right isClosed_closure)
      (fun x hx => ⟨cb hx.2, (sub hx.1).2⟩) _ _ loc
    intro x hmem
    have nz : χ x * u x ≠ 0 := hmem
    have z := mul_ne_zero_iff.mp nz
    exact ⟨supp z.2, hx ▸ subset_tsupport χ z.1⟩
  have left : (h.sub loc).pair ∈ dirichlet Ω := by
    refine a (K \ A) (c.diff oA) ?_ _ _ (h.sub loc) ?_
    · intro x hx
      exact ⟨Classical.byContradiction fun hn => hx.2 (inA ⟨hx.1, hn⟩), (sub hx.1).2⟩
    · intro x hmem
      have nz : u x - χ x * u x ≠ 0 := hmem
      refine ⟨supp (show u x ≠ 0 from fun z => nz (by rw [z, mul_zero, sub_zero])), ?_⟩
      intro hA
      exact nz (by rw [(one x).mp (subset_closure hA), one_mul, sub_self])
  rw [h.pair_sub loc] at left
  simpa using dirichlet_sub left (dirichlet_sub (dirichlet_zero Ω) right)

theorem whole_patch (o : IsOpen Ω) (bounded : Bornology.IsBounded Ω)
    (geo : SegmentDomain Ω) :
    ∃ V, closure Ω ⊆ V ∧ IsOpen V ∧ Patch Ω V := by
  let P : Set R → Prop := fun S => ∃ V, S ⊆ V ∧ IsOpen V ∧ Patch Ω V
  have inner : Patch Ω Ω := fun K c s _ _ h supp =>
    h.interior_mem o c (fun _ hx => (s hx).1) supp
  apply bounded.isCompact_closure.induction_on (p := P)
  · exact ⟨Ω, empty_subset _, o, inner⟩
  · rintro S T sub ⟨V,hV,ov,pv⟩
    exact ⟨V, sub.trans hV, ov, pv⟩
  · rintro S T ⟨V,hV,ov,pv⟩ ⟨W,hW,ow,pw⟩
    exact ⟨V ∪ W, union_subset_union hV hW, ov.union ow, patch_union ov ow pv pw⟩
  · intro x hx
    by_cases inside : x ∈ Ω
    · exact ⟨Ω, mem_nhdsWithin_of_mem_nhds (o.mem_nhds inside), Ω, Subset.rfl, o, inner⟩
    obtain ⟨V, ov, xv, a, inward⟩ := geo x ⟨hx, fun h => inside (interior_subset h)⟩
    refine ⟨V, mem_nhdsWithin_of_mem_nhds (ov.mem_nhds xv), V, Subset.rfl, ov, ?_⟩
    intro K c s u d h supp
    exact h.inward_mem o c a (inward.mono fun _ ht x hx => ht x (s hx)) supp

/-- Every ambient H¹ function zero off a bounded segment domain lies in
the genuine H¹₀ closure. Here D is arbitrary and can be all of L². -/
theorem trace_of_segments (o : IsOpen Ω) (bounded : Bornology.IsBounded Ω)
    (geo : SegmentDomain Ω) (D : Submodule ℝ Y) : TraceOn Ω D := by
  intro g _ first off
  obtain ⟨V, hv, _, patch⟩ := whole_patch o bounded geo
  obtain ⟨d, h⟩ := weak_of_first o first off
  have supp : Function.support (Ω.indicator ⇑g) ⊆ closure Ω :=
    support_indicator_subset.trans subset_closure
  have e := (BondGraph.representative o.measurableSet off).2
  exact ⟨h.pair, patch (closure Ω) bounded.isCompact_closure
    (subset_inter hv Subset.rfl) _ _ h supp, (BondGraph.lp_eq h.state e).symm⟩

#print axioms trace_of_segments

end NonLocalLib.Application.N2
