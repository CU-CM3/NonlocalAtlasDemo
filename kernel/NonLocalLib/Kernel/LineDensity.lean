module
public import NonLocalLib.Kernel.SingularSlope
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Essential differentiation of locally represented slices
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Kernel.Slicing
open MeasureTheory Filter Topology Set Metric
open scoped ENNReal NNReal RealInnerProductSpace
open NonLocalLib.Kernel.SliceLimit
variable {μ ν : Measure ℝ} {w f g : ℝ → ℝ} {a b t : ℝ}

theorem primitive_slope (hf : Integrable f volume) (hg : Integrable g μ)
    (hs : μ ⟂ₘ (volume : Measure ℝ)) (hr : represented w f μ g a b) :
    ∀ᵐ x ∂volume, x ∈ Ioo a b → EssentialDerivAt w (f x) x := by
  obtain ⟨c,hc⟩ := hr
  filter_upwards [diff_regular hf,diff_singular hg hs,(ae_restrict_iff' measurableSet_Ioo).mp hc]
    with x hx hz he hx'
  have hd := ((hx.add hz).add_const c)
  rw [add_zero] at hd
  apply ((hasDerivAt_iff_tendsto_slope.mp hd).mono_left inf_le_left).congr'
  have ha := local_ae (v:=fun y => cumulative volume f y + cumulative μ g y + c)
    (F:=𝓝[≠] x) nhdsWithin_le_nhds hx' hc
  filter_upwards [ha] with y hy
  simp only [slope_def_field,he hx',hy,Pi.add_apply]

theorem local_slope {U : Set ℝ} (hU : IsOpen U)
    (hf : Integrable f volume) (hg : Integrable g μ) (hs : μ ⟂ₘ (volume : Measure ℝ))
    (hr : ∀ t ∈ U, ∃ a b : ℝ, t ∈ Ioo a b ∧ represented w f μ g a b) :
    ∀ᵐ x ∂volume.restrict U, EssentialDerivAt w (f x) x := by
  have ht : ∀ x : U, ∃ a b : ℝ, x.val ∈ Ioo a b ∧ represented w f μ g a b :=
    fun x => hr x.val x.property
  choose l r hmem h using ht
  let I (x : U) := Ioo (l x) (r x)
  obtain ⟨F,hF,hI⟩ := TopologicalSpace.isOpen_iUnion_countable I (fun _ => isOpen_Ioo)
  have hl : ∀ᵐ y ∂volume, ∀ x ∈ F, y ∈ I x → EssentialDerivAt w (f y) y :=
    (ae_ball_iff hF).mpr fun x _ => primitive_slope hf hg hs (h x)
  rw [ae_restrict_iff' hU.measurableSet]
  filter_upwards [hl] with y hy hu
  have hm : y ∈ ⋃ x ∈ F, I x := by
    rw [hI]
    exact Set.mem_iUnion.mpr ⟨⟨y,hu⟩,hmem ⟨y,hu⟩⟩
  obtain ⟨x,hx,hi⟩ := Set.mem_iUnion₂.mp hm
  exact hy x hx hi

theorem singular_count {A : Set ℝ} (hA : A.Countable) :
    Measure.count.restrict A ⟂ₘ (volume : Measure ℝ) := by
  refine Measure.MutuallySingular.mk (s:=Aᶜ) ?_ (hA.measure_zero volume)
    (by rw [compl_union_self])
  rw [Measure.restrict_apply hA.measurableSet.compl,compl_inter_self,measure_empty]

#print axioms primitive_slope
#print axioms local_slope
#print axioms singular_count

end NonLocalLib.Kernel.Slicing
