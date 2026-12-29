module
public import NonLocalLib.Kernel.TimeSlice
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Time differentiation and compact spatial sections
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Kernel.TimeProbes
open MeasureTheory Filter Topology Set Metric
open scoped ENNReal NNReal RealInnerProductSpace
open NonLocalLib.Kernel.SliceLimit
variable {d : ℕ} {U : Set (Body d)} {T : ℝ}
variable {E : Type*} [NormedAddCommGroup E]
variable {F G : ℝ × Body d → E}
  {V W : ℝ → SliceField U E}

theorem slice_deriv [InnerProductSpace ℝ E] [IsFiniteMeasure (volume.restrict U)]
    (hV : ∀ t, ⇑(V t) =ᵐ[volume.restrict U] sectionAt F t)
    (hW : ∀ t, ⇑(W t) =ᵐ[volume.restrict U] sectionAt G t)
    (hu : UniformContinuous G)
    (hd : ∀ x t, HasDerivAt (fun r => F (r,x)) (G (t,x)) t) (t : ℝ) :
    HasDerivAt V (W t) t := by
  rw [hasDerivAt_iff_tendsto_slope,Metric.tendsto_nhdsWithin_nhds]
  intro η hη
  obtain ⟨c,hc,h⟩ := close_slices (E := E) (U := U) η hη
  obtain ⟨r,hr,h'⟩ := Metric.uniformContinuous_iff.mp hu c hc
  refine ⟨r,hr,fun s hs hs' => h _ _ ?_⟩
  rw [slope_def_module]
  filter_upwards [Lp.coeFn_smul (s-t)⁻¹ (V s-V t),Lp.coeFn_sub (V s) (V t),hV s,hV t,hW t]
    with x hy hz ha hb hm
  rw [hy,Pi.smul_apply,hz,Pi.sub_apply,ha,hb,hm]
  change ‖slope (fun a => F (a,x)) t s - G (t,x)‖ ≤ c
  obtain ⟨b,hb',he⟩ := slope_by_projection (hd x) (show s ≠ t from hs)
  refine he.trans ?_
  rw [← dist_eq_norm]
  exact (h' (show dist (b,x) (t,x) < r by
    rw [dist_prod_same_right]; exact hb'.trans_lt hs')).le

theorem section_support (F : ℝ × Body d → E) (t : ℝ) :
    tsupport (sectionAt F t) ⊆ (fun x => (t,x)) ⁻¹' tsupport F :=
  tsupport_comp_subset_preimage F (continuous_const.prodMk continuous_id)

theorem section_compact (hk : HasCompactSupport F) (t : ℝ) :
    HasCompactSupport (sectionAt F t) := by
  refine (hk.image (continuous_snd (X := ℝ))).of_isClosed_subset (isClosed_tsupport _) ?_
  intro x hx
  exact ⟨(t,x),section_support F t hx,rfl⟩

theorem section_mem (hc : Continuous F) (hk : HasCompactSupport F)
    (U : Set (Body d)) (t : ℝ) :
    MemLp (sectionAt F t) 2 (volume.restrict U) := by
  have h : Continuous (sectionAt F t) := hc.comp (continuous_const.prodMk continuous_id)
  obtain ⟨M,hM⟩ := (section_compact hk t).exists_bound_of_continuous h
  exact (section_compact hk t).memLp_of_bound h.aestronglyMeasurable M (.of_forall hM)

def curve (U : Set (Body d)) (hc : Continuous F) (hk : HasCompactSupport F)
    (t : ℝ) : SliceField U E := (section_mem hc hk U t).toLp _

theorem curve_rep (U : Set (Body d)) (hc : Continuous F) (hk : HasCompactSupport F)
    (t : ℝ) : ⇑(curve U hc hk t) =ᵐ[volume.restrict U] sectionAt F t :=
  (section_mem hc hk U t).coeFn_toLp

theorem curve_zero (U : Set (Body d)) (hc : Continuous F) (hk : HasCompactSupport F)
    (t : ℝ) (ht : t ∉ Ioo 0 T) (hs : tsupport F ⊆ Ioo 0 T ×ˢ U) :
    curve U hc hk t = 0 := by
  apply Lp.ext
  filter_upwards [curve_rep U hc hk t,Lp.coeFn_zero E 2 (volume.restrict U)] with x hx h
  rw [hx,h]
  exact image_eq_zero_of_notMem_tsupport fun h' => ht (hs (section_support F t h')).1

#print axioms slice_deriv
#print axioms section_support
#print axioms section_compact
#print axioms section_mem
#print axioms curve_rep
#print axioms curve_zero

end NonLocalLib.Kernel.TimeProbes
