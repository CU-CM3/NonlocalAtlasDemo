module

public import NonLocalLib.Application.I6FifthPackets
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Uniform sine approximation of compactly supported functions on the box
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.I6.Graded.Fifth
open MeasureTheory Filter Topology Set Metric
open scoped ENNReal NNReal RealInnerProductSpace
open H7Continue Reference
variable {d N : ℕ} {h C A ρ : ℝ}
    {ι σ : Type*} [Fintype ι] [DecidableEq ι]
    {T : Board d h C N ι σ}
namespace Axes
variable (E : Axes d)

variable (hx : E.region T)
include hx

theorem separates : (E.multipliers T).SeparatesPoints := by
  intro x y hxy
  obtain ⟨i,hi⟩ : ∃ i, E.angle i x.1 ≠ E.angle i y.1 :=
    not_forall.mp fun h => hxy (Subtype.ext (E.angle_injective h))
  exact ⟨E.cosine T i,⟨E.cosine T i,E.cosine_member T i,rfl⟩,fun h =>
    hi (Real.strictAntiOn_cos.injOn (E.angles hx x.2 i) (E.angles hx y.2 i) h)⟩

theorem quotient {f : Plane d → ℝ} (hc : Continuous f) (hf : tsupport f ⊆ interior (body T)) :
    ∃ g : C(↥(body T),ℝ), g * E.sine T (fun _ => 1) =
      ⟨fun x => f x.1,hc.comp continuous_subtypeVal⟩ := by
  let u := E.atom fun _ => 1
  have hz {x : Plane d} (hx' : x ∉ interior (body T)) : x ∉ tsupport f :=
    fun h => hx' (hf h)
  have hq : Continuous (fun x => f x / u x) := by
    apply continuous_iff_continuousAt.mpr
    intro x
    by_cases hi : x ∈ interior (body T)
    · exact hc.continuousAt.div (E.atom_cont _).continuousAt (E.positive hx hi).ne'
    apply (continuousAt_const (y := (0:ℝ))).congr
    filter_upwards [(isClosed_tsupport f).isOpen_compl.mem_nhds (hz hi)] with y hy
    rw [image_eq_zero_of_notMem_tsupport hy,zero_div]
  refine ⟨⟨_,hq.comp continuous_subtypeVal⟩,?_⟩
  ext x
  change f x.1 / u x.1 * u x.1 = f x.1
  by_cases hi : x.1 ∈ interior (body T)
  · exact div_mul_cancel₀ _ (E.positive hx hi).ne'
  rw [image_eq_zero_of_notMem_tsupport (hz hi),zero_div,zero_mul]

theorem sine_closure {f : Plane d → ℝ} (hc : Continuous f)
    (hf : tsupport f ⊆ interior (body T)) :
    (⟨fun x => f x.1,hc.comp continuous_subtypeVal⟩ : C(↥(body T),ℝ)) ∈
      (E.packet T).topologicalClosure := by
  let _ : CompactSpace (body T) := isCompact_iff_compactSpace.mp (compact_body T)
  obtain ⟨g,hg⟩ := E.quotient hx hc hf
  rw [← hg]
  have he : g ∈ (E.multipliers T).topologicalClosure :=
    ContinuousMap.continuousMap_mem_subalgebra_closure_of_separatesPoints _
      (E.separates hx) g
  have hi := E.sine_member T (fun _ => 1)
  have h₀ : Continuous (fun z : C(↥(body T),ℝ) => z * E.sine T (fun _ => 1)) :=
    continuous_id.mul continuous_const
  exact closure_minimal (s := (E.multipliers T : Set C(↥(body T),ℝ)))
    (t := (fun z => z * E.sine T (fun _ => 1)) ⁻¹'
      ((E.packet T).topologicalClosure : Set C(↥(body T),ℝ)))
    (fun z hz => (E.packet T).le_topologicalClosure (hz _ hi))
    ((E.packet T).isClosed_topologicalClosure.preimage h₀) he

#print axioms sine_closure

end Axes

end NonLocalLib.Application.I6.Graded.Fifth
