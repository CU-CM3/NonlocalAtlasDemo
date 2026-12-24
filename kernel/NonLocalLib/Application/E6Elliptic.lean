module

public import NonLocalLib.Application.E6TraceStep
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# E5 / E6 · Solving the complete natural jump resolvent

The maximum principle uses the signed level test and the equation,
not an assumption that the solver returns bounded outputs. A change
of representative yields an actual L¹-valued solver for every bounded
integrable input. The argument applies to every jump measure absolutely
continuous with respect to the product measure.
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.E6Elliptic
open MeasureTheory Real Set Filter Topology E6TraceStep E6StepMoment E6StepCut
open E6Mild E6MildTests E5Tests NonLocalLib.Kernel ImplicitFlow ContractiveExtension
open scoped RealInnerProductSpace ENNReal

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} {κ : Measure (X × X)}
    {u v f g : X → ℝ} {m h B : ℝ} {G F : Energy κ}

theorem maximum (hm : 0 < m) (hh : 0 < h) (hB : 0 < B)
    (hu : E6Jump.Step μ κ m h u f G) (hm' : Measurable u)
    (hf : Integrable f μ) (hbound : Cap μ f B) : Cap μ u B := by
  obtain ⟨W,hw⟩ := response_test hu B
  let w := response m B ∘ u
  have h₀ : E6Jump.Trace μ m w := by
    have hi : Integrable w μ :=
      (response_int hm hB hm' hu.finite).mono' hw.meas.aestronglyMeasurable
        (Eventually.of_forall fun _ => by rw [Real.norm_eq_abs]; exact le_rfl)
    have hc : Cap μ w 1 := Eventually.of_forall fun _ => cut_bound _ _
    exact finite_power (le_add_of_nonneg_right (inv_nonneg.mpr hm.le)) hi hc
  have hpos : 0 ≤ ⟪G,W⟫ := by
    rw [L2.inner_def]
    apply integral_nonneg_of_ae
    filter_upwards [hu.power.rep,hw.rep] with z hz hz'
    rw [Real.inner_apply,hz,hz']
    exact response_nonneg _ _ _ _
  have he := hu.equation _ _ hw h₀
  rw [real_inner_smul_left] at he
  let v := fun x => u x*w x - f x*w x
  have hv : ∀ᵐ x ∂μ, 0 ≤ v x := by
    filter_upwards [hbound] with x hx
    apply sub_nonneg.mpr
    apply (le_abs_self _).trans
    rw [abs_mul]
    exact (mul_le_mul_of_nonneg_right hx (abs_nonneg _)).trans (response_sign hm hB _)
  have hi : Integrable v μ := (hw.pair hu.finite).sub (hw.pair hf)
  have hz : (∫ x, v x ∂μ) = 0 := by
    apply le_antisymm _ (integral_nonneg_of_ae hv)
    unfold v
    rw [integral_sub (hw.pair hu.finite) (hw.pair hf)]
    exact he.trans_le (neg_nonpos.mpr (mul_nonneg hh.le hpos))
  filter_upwards [hbound,(integral_eq_zero_iff_of_nonneg_ae hv hi).mp hz] with x hx hh'
  by_contra! h
  have hw' : w x ≠ 0 := mt (response_zero hm hB (u x)).mp h.not_ge
  have he' : (u x-f x)*w x = 0 := by rw [sub_mul]; exact hh'
  exact h.not_ge ((congrArg abs (sub_eq_zero.mp
    ((mul_eq_zero.mp he').resolve_right hw'))).trans_le hx)

theorem same (hk : κ ≪ μ.prod μ) (hs : E6Jump.Step μ κ m h u f G)
    (hv : Measurable v) (he : v =ᵐ[μ] u) : E6Jump.Step μ κ m h v f G := by
  refine ⟨hs.finite.congr he.symm,⟨?_,?_⟩,?_,?_⟩
  · unfold pressure
    fun_prop
  · filter_upwards [hs.power.rep,E6TraceGraph.pairwise hk he] with z hz hx
    rw [hz,inc,inc,Function.comp_apply,Function.comp_apply,Function.comp_apply,
      Function.comp_apply,hx.1,hx.2]
  · exact Integrable.congr hs.trace (he.symm.fun_comp
      (fun s => |pressure m s|^(E6Jump.q m)))
  intro w W hw hi
  have h₁ : E5Tests.dual μ v w = E5Tests.dual μ u w := by
    apply integral_congr_ae
    filter_upwards [he] with x hx
    rw [hx]
  rw [h₁]
  exact hs.equation _ _ hw hi

theorem solve (hk : κ ≪ μ.prod μ) (hm : 0 < m) (hh : 0 < h) (f : bounded μ) :
    ∃ u : bounded μ, ∃ G, E6Jump.Step μ κ m h u.val f.val G := by
  obtain ⟨B,hB,hf⟩ := E6StepMoment.bound f
  have hi := L1.integrable_coeFn f.val
  obtain ⟨u,G,hr⟩ := E6TraceStep.minimize hk hm hh hi hf
  have hs := E6TraceStep.finite hr hm hh hi
  have hb := maximum hm hh hB hs hr.meas hi hf
  let U := hs.finite.toL1 u
  have he : (U : X → ℝ) =ᵐ[μ] u := hs.finite.coeFn_toL1
  have hmu := (Lp.stronglyMeasurable U).measurable
  have hu : MemLp U ∞ μ := by
    apply memLp_top_of_bound hmu.aestronglyMeasurable B
    filter_upwards [he,hb] with x hx hx'
    rw [hx,Real.norm_eq_abs]
    exact hx'
  exact ⟨⟨U,hu⟩,G,same hk hs hmu he⟩

theorem stationary (hk : κ ≪ μ.prod μ) (hm : 0 < m) :
    ∃ J : Resolver μ, Stationary μ κ m J := by
  have hsol (h : ℝ) (f : bounded μ) : ∃ u : bounded μ, 0 < h →
      ∃ G, E6Jump.Step μ κ m h u.val f.val G := by
    by_cases hh : 0 < h
    · obtain ⟨u,hu⟩ := solve hk hm hh f
      exact ⟨u,fun _ => hu⟩
    exact ⟨f,fun h' => (hh h').elim⟩
  choose J hJ using hsol
  exact ⟨J,fun h hh f => hJ h f hh⟩

theorem unique (hm : 0 < m) (hh : 0 < h) (hf : Integrable f μ)
    (hu : E6Jump.Step μ κ m h u f G) (hv : E6Jump.Step μ κ m h v f F) : u =ᵐ[μ] v := by
  have hz : OrderGap.gap μ f f = 0 := (OrderGap.ordered hf hf).mpr (EventuallyLE.rfl)
  have h₁ := (OrderGap.ordered hu.finite hv.finite).mp (le_antisymm
    ((hu.gap hv hm hh hf hf).trans_eq hz) (OrderGap.nonnegative _ _ _))
  have h₂ := (OrderGap.ordered hv.finite hu.finite).mp (le_antisymm
    ((hv.gap hu hm hh hf hf).trans_eq hz) (OrderGap.nonnegative _ _ _))
  filter_upwards [h₁,h₂] with x hx hy
  exact le_antisymm hx hy

theorem nonnegative (hm : 0 < m) (hh : 0 < h) (hf : Integrable f μ)
    (hu : E6Jump.Step μ κ m h u f G) (hn : 0 ≤ᵐ[μ] f) : 0 ≤ᵐ[μ] u := by
  have hz := zero_step μ κ m h hm
  have hh' := (OrderGap.ordered hz.finite hf).mpr hn
  exact (OrderGap.ordered hz.finite hu.finite).mp (le_antisymm
    ((hz.gap hu hm hh hz.finite hf).trans_eq hh') (OrderGap.nonnegative _ _ _))

#print axioms stationary
#print axioms unique

end NonLocalLib.Application.E6Elliptic
