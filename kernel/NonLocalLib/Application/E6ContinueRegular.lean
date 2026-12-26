module

public import NonLocalLib.Application.E6ContinueRate
public import NonLocalLib.Application.E6ContinueScale
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# E6 · Recovering the L¹ time derivative on every positive-time strip

The sections of the measurable representative are absolutely continuous
in time for almost every spatial point. Their derivatives have uniformly
bounded spatial L¹ norms. This is the density of the distributional
derivative, with no residual singular measure.
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.E6Continue
open MeasureTheory Filter Topology Real Set
open E6Mild E6MildTests E6StepMoment E5Tests
open NonLocalLib.Kernel ImplicitFlow ContractiveExtension
open scoped NNReal ENNReal RealInnerProductSpace


variable {X : Type*} [MeasurableSpace X] {μ : Measure X} {κ : Measure (X × X)}
    {a b t p L m B : ℝ} {Z W : X × ℝ → ℝ} {U : ℝ → Lp ℝ 1 μ} {G : ℝ → Energy κ}

/-- A representative and a density on the whole open strip. The integral
identity holds simultaneously at all times on any compact subinterval. -/
def Regular (μ : Measure X) (a L : ℝ) (U : ℝ → Lp ℝ 1 μ) : Prop :=
  ∃ u q : X × ℝ → ℝ, Measurable u ∧ Measurable q ∧
    (∀ t ≥ a, ∀ᵐ x ∂μ, u (x,t) = U t x) ∧
    (∀ᵐ t ∂volume.restrict (Ioi a), Integrable (fun x => q (x,t)) μ ∧
      (∫ x, |q (x,t)| ∂μ) ≤ L) ∧
    ∀ b ≥ a, Integrable q (μ.prod (volume.restrict (Ioc a b))) ∧
      ∀ᵐ x ∂μ, AbsolutelyContinuousOnInterval (fun t => u (x,t)) a b ∧
        ∀ t ∈ uIcc a b, u (x,t) = u (x,a) + ∫ r in a..t, q (x,r)

theorem Change.on_slab [SFinite μ] (h : Change μ a p Z W U) (hb : a ≤ b)
    (hl : ∀ t ≥ a, ∀ s ≥ t, ‖U s - U t‖ ≤ L*(s-t)) :
    Integrable (field p Z W) (μ.prod (volume.restrict (Ioc a b))) := by
  have he := h.estimate hb hl
  rw [integrable_prod_iff' h.field_meas.aestronglyMeasurable]
  refine ⟨he.mono fun _ ht => ht.1,(integrable_const L).mono'
    h.field_meas.stronglyMeasurable.norm.integral_prod_left'.aestronglyMeasurable ?_⟩
  filter_upwards [he] with t ht
  rw [Real.norm_eq_abs,abs_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
  simpa only [Real.norm_eq_abs] using ht.2

theorem ae_ray {P : ℝ → Prop}
    (h : ∀ b ≥ a, ∀ᵐ t ∂volume.restrict (Ioc a b), P t) :
    ∀ᵐ t ∂volume.restrict (Ioi a), P t := by
  have H (n : ℕ) : ∀ᵐ t : ℝ, t ∈ Ioc a (a+n) → P t :=
    (ae_restrict_iff' measurableSet_Ioc).mp (h _ (le_add_of_nonneg_right (Nat.cast_nonneg n)))
  rw [ae_restrict_iff' measurableSet_Ioi]
  filter_upwards [ae_all_iff.mpr H] with t ht ht'
  obtain ⟨n,hn⟩ := exists_nat_ge (t-a)
  exact ht n ⟨ht',by linarith only [hn]⟩

-- claim: E6-t8-1@1
/-- The step ruling out a singular part in the time derivative, once
the signed power has absolutely continuous sections and the L¹ increments
have a uniform bound. Neither absolute continuity of the recovered
solution nor integrability of its candidate derivative is assumed. -/
theorem Change.regular [SFinite μ] (h : Change μ a p Z W U)
    (hl : ∀ t ≥ a, ∀ s ≥ t, ‖U s - U t‖ ≤ L*(s-t)) :
    Regular μ a L U := by
  refine ⟨fun z => pressure p (Z z),field p Z W,
    (pcontinuous h.positive).measurable.comp h.state,h.field_meas,h.same,
    ae_ray fun _ hb => h.estimate hb hl,?_⟩
  intro b hb
  have hi := h.on_slab hb hl
  refine ⟨hi,?_⟩
  filter_upwards [h.path b hb,hi.prod_right_ae] with x hx hi'
  exact inverse_ac (w := fun t => W (x,t)) h.positive hx.1 hx.2
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le hb).mpr hi')

theorem Strip.regular [SigmaFinite μ] (h : Strip μ κ m a U G B) (hm : 0 < m)
    (hl : ∀ t ≥ a, ∀ s ≥ t, ‖U s - U t‖ ≤ L*(s-t)) :
    Regular μ a L U := by
  obtain ⟨V,_,hV⟩ := h.primitive hm
  let Z := zed m (U a)
  have hp := midpoint_pos hm
  have hv := (Lp.stronglyMeasurable V).measurable
  have h' : Change μ a (midpoint m)⁻¹ (E6Continue.primitive a Z V) V U := by
    refine ⟨inv_pos.mpr hp,primitive_meas (zed_meas hm _) hv a,hv,?_,
      fun b _ => primitive_ac V Z a b⟩
    intro t ht
    filter_upwards [hV t ht] with x hx
    unfold Z
    rw [hx]
    exact recover_eq hp _
  exact h'.regular hl

open Module

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] [Nontrivial E]
    {ν : Measure E} [ν.IsAddHaarMeasure] {σ c : ℝ}
    {R : Resolver ν} {V : Flow (bounded ν)}

theorem nonlinear_regular (hσ : σ ∈ Ioo (0:ℝ) 2) (hm : 0 < m) (hn : m ≠ 1)
    (hc : 0 < c) (hV : BoundedFlow (jumps ν σ c) m R V)
    {f : Lp ℝ 1 ν} (hf : Admissible ν m σ f) (ha : 0 < a) :
    Regular ν a (2*‖f‖/(|m-1| * a)) (fun t => V.evolve t.toNNReal f) := by
  obtain ⟨_,_,hs⟩ := fractional_strip hσ hm hc hV hf ha
  apply hs.regular hm
  intro t ht s hs
  exact travel (law hV hm hn f) hn ((V.time hV.time f).comp continuous_real_toNNReal) ha ht hs

namespace Change
#print axioms regular
end Change

#print axioms nonlinear_regular

end NonLocalLib.Application.E6Continue
