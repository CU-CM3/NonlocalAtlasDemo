module
public import NonLocalLib.Kernel.FillSegments
public import NonLocalLib.Kernel.EndGaps
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Removing isolated punctures on almost every observation line
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Kernel.SliceLimit
open MeasureTheory Filter Topology Set Metric
open scoped ENNReal NNReal RealInnerProductSpace
variable {d : ℕ} {q : Body d} {U O : Set (Body d)}
variable {V : Type*} [NormedAddCommGroup V] [MeasurableSpace V] {w : Body d → V}
variable {f J : ℝ → ℝ} {a b M C K ε : ℝ} {δ : ℕ → ℝ}
variable (P : Projection (Body d) V)
open NonLocalLib.Kernel.Slicing

theorem segment_open (hU : IsOpen U) (a b : ℝ) :
    IsOpen {p : Body d × Body d | ∀ t ∈ Icc a b, p.2 + t • p.1 ∈ U} := by
  let H := fun z : (Body d × Body d) × ℝ => z.1.2 + z.2 • z.1.1
  have hc : Continuous H := by unfold H; fun_prop
  refine isOpen_iff_forall_mem_open.mpr ?_
  intro p hp
  have hi : ({p} : Set (Body d × Body d)) ×ˢ Icc a b ⊆ H ⁻¹' U := by
    rintro ⟨q,t⟩ ⟨hq,ht⟩
    change q = p at hq
    subst q
    exact hp t ht
  obtain ⟨X,Y,hX,_,hp',hY,hXY⟩ := generalized_tube_lemma isCompact_singleton
    isCompact_Icc (hU.preimage hc) hi
  exact ⟨X,fun z hz t ht => hXY (show (z,t) ∈ X ×ˢ Y from ⟨hz,hY ht⟩),hX,hp' rfl⟩

theorem lines_fill {ι : Type*} [MeasurableSpace ι] {μ : Measure ι} [SFinite μ]
    {e : ι → Body d} (he : Measurable e) (hU : IsOpen U) (hi : includesDensityOne U)
    {a b : ℝ} (hab : a < b) :
    ∀ᵐ p ∂μ.prod volume, (∀ᵐ t : ℝ, t ∈ Ioo a b → t ∈ windowSet U e p) →
      Icc a b ⊆ windowSet U e p := by
  have h₁ : MeasurableSet {p | ∀ᵐ t : ℝ, t ∈ Ioo a b → t ∈ windowSet U e p} :=
    ae_section_set ((measurableSet_Ioo.preimage measurable_snd).imp
      (hU.measurableSet.preimage (point_meas he)))
  have h₂ : MeasurableSet {p | Icc a b ⊆ windowSet U e p} :=
    (segment_open hU a b).measurableSet.preimage ((he.comp measurable_fst).prodMk measurable_snd)
  rw [Measure.ae_prod_iff_ae_ae (h₁.imp h₂)]
  exact .of_forall fun i => fills_segment hU hi hab (e i)

#print axioms segment_open
#print axioms lines_fill

end NonLocalLib.Kernel.SliceLimit
