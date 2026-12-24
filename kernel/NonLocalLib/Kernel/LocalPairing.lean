module

public import NonLocalLib.Kernel.Translation
import Mathlib.Tactic.Ring

/-!
# Local integration by parts for translation kernels

For a test supported in Ω one only needs the field in L¹(Ω) and the
jump integral with first endpoint in Ω. The second endpoint may lie
arbitrarily far away. Reversing each edge transports the exterior tail
to the controlled part of the product space.
-/

@[expose] public section

open MeasureTheory Function Set
open scoped RealInnerProductSpace

noncomputable section

namespace NonLocalLib.Kernel.Translation

variable {X E : Type*} [AddCommGroup X] [MeasurableSpace X] [MeasurableAdd₂ X]
    [MeasurableNeg X] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {μ : Measure X} {Ω : Set X} {f : X → ℝ} {φ K : X → E} {B : ℝ}

/-- Reverse a directed edge encoded by its start and its increment. -/
def reverseEdge : (X × X) ≃ᵐ (X × X) where
  toFun p := (p.1 + p.2, -p.2)
  invFun p := (p.1 + p.2, -p.2)
  left_inv p := by simp
  right_inv p := by simp
  measurable_toFun := (measurable_fst.add measurable_snd).prodMk measurable_snd.neg
  measurable_invFun := (measurable_fst.add measurable_snd).prodMk measurable_snd.neg

variable [SFinite μ]

theorem reverseEdge_preserving [μ.IsAddLeftInvariant] :
    MeasurePreserving reverseEdge (μ.prod μ) (μ.prod μ) :=
  (measurePreserving_add_prod_neg μ μ).comp Measure.measurePreserving_swap

omit [MeasurableAdd₂ X] [MeasurableNeg X] in
/-- Extend an integrable pairing by zero away from the test support. -/
theorem paired_integrable_on (hΩ : MeasurableSet Ω) (hφ : StronglyMeasurable φ)
    (hsupp : ∀ x, x ∉ Ω → φ x = 0) (hb : ∀ x, ‖φ x‖ ≤ B)
    (h : Integrable (uncurry (slope K f)) ((μ.restrict Ω).prod μ)) :
    Integrable (fun p : X × X => ⟪φ p.1, slope K f p.1 p.2⟫) (μ.prod μ) := by
  let J := fun p : X × X => ⟪φ p.1, slope K f p.1 p.2⟫
  have hJ : IntegrableOn J (Ω ×ˢ univ) (μ.prod μ) := by
    unfold IntegrableOn
    rw [← Measure.prod_restrict, Measure.restrict_univ]
    exact paired_integrable hφ hb h
  refine (hJ.integrable_indicator (hΩ.prod MeasurableSet.univ)).congr ?_
  filter_upwards with p
  by_cases hx : p.1 ∈ Ω
  · exact indicator_of_mem (show p ∈ Ω ×ˢ (univ : Set X) from ⟨hx, trivial⟩) J
  · simp [hx, hsupp p.1 hx]

variable [μ.IsAddLeftInvariant]

/-- Recover absolute integrability of the *global* product f div φ from
data local in the first endpoint. No bound on the mass of the kernel
alone is required. -/
theorem local_test_integrable {d : X → ℝ} (hΩ : MeasurableSet Ω)
    (hf : IntegrableOn f Ω μ) (hφ : StronglyMeasurable φ)
    (hsupp : ∀ x, x ∉ Ω → φ x = 0) (hb : ∀ x, ‖φ x‖ ≤ B)
    (hk : StronglyMeasurable K) (hodd : ∀ z, K (-z) = -K z)
    (hd : Integrable d μ) (hdom : ∀ x z, ‖φ (x + z) - φ x‖ * ‖K z‖ ≤ d z)
    (h : Integrable (uncurry (slope K f)) ((μ.restrict Ω).prod μ)) :
    Integrable (fun p : X × X => f p.1 * trace K φ p.1 p.2) (μ.prod μ) := by
  let A := fun p : X × X => Ω.indicator f p.1 * trace K φ p.1 p.2
  let J := fun p : X × X => ⟪φ p.1, slope K f p.1 p.2⟫
  have ha : Integrable A (μ.prod μ) :=
    test_integrable (hf.integrable_indicator hΩ) hφ hk hd hdom
  have hj : Integrable J (μ.prod μ) := paired_integrable_on hΩ hφ hsupp hb h
  have ht := (reverseEdge_preserving (μ := μ)).integrable_comp_of_integrable (ha.sub hj)
  refine (ha.add (ht.indicator (measurable_fst hΩ.compl))).congr ?_
  filter_upwards with p
  by_cases hx : p.1 ∈ Ω
  · simp [A, hx]
  by_cases hy : p.1 + p.2 ∈ Ω
  · simp [A, J, hx, hy, hsupp _ hx, reverseEdge, trace, slope, hodd, real_inner_smul_right]
    ring
  · simp [A, J, hx, hy, hsupp _ hx, hsupp _ hy, reverseEdge, trace, slope]

variable [CompleteSpace E]

/-- Both global pairings are absolutely integrable and obey the adjoint
identity even for a field which is only integrable on the test support. -/
theorem local_parts {d : X → ℝ} (hΩ : MeasurableSet Ω)
    (hf : IntegrableOn f Ω μ) (hφ : StronglyMeasurable φ)
    (hsupp : ∀ x, x ∉ Ω → φ x = 0) (hb : ∀ x, ‖φ x‖ ≤ B)
    (hk : StronglyMeasurable K) (hodd : ∀ z, K (-z) = -K z)
    (hd : Integrable d μ) (hdom : ∀ x z, ‖φ (x + z) - φ x‖ * ‖K z‖ ≤ d z)
    (h : Integrable (uncurry (slope K f)) ((μ.restrict Ω).prod μ)) :
    Integrable (fun x => f x * divergence μ K φ x) μ ∧
    Integrable (fun x => ⟪φ x, gradient μ K f x⟫) μ ∧
    (∫ x, f x * divergence μ K φ x ∂μ) = -(∫ x, ⟪φ x, gradient μ K f x⟫ ∂μ) := by
  let A := fun p : X × X => f p.1 * trace K φ p.1 p.2
  let J := fun p : X × X => ⟪φ p.1, slope K f p.1 p.2⟫
  have ha : Integrable A (μ.prod μ) :=
    local_test_integrable hΩ hf hφ hsupp hb hk hodd hd hdom h
  have hj : Integrable J (μ.prod μ) := paired_integrable_on hΩ hφ hsupp hb h
  have hr := reverseEdge_preserving (μ := μ)
  have hjr := hr.integrable_comp_of_integrable hj
  have haj : (∫ p, (A + J ∘ reverseEdge) p ∂μ.prod μ) = 0 := by
    rw [integral_prod_symm _ (ha.add hjr)]
    apply integral_eq_zero_of_ae
    filter_upwards with z
    let W := fun x => Ω.indicator f x * ⟪φ x, K z⟫
    have hw : Integrable W μ := by
      apply (hf.integrable_indicator hΩ).mul_bdd (c := B * ‖K z‖)
        (hφ.inner stronglyMeasurable_const).aestronglyMeasurable
      filter_upwards with x
      exact (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right (hb x) (norm_nonneg _))
    have hw' (x : X) : W x = f x * ⟪φ x, K z⟫ := by
      by_cases hx : x ∈ Ω
      · simp [W, hx]
      · simp [W, hx, hsupp _ hx]
    calc
      _ = ∫ x, W (x + z) - W x ∂μ := by
        apply integral_congr_ae
        filter_upwards with x
        simp [A, J, reverseEdge, trace, slope, hw', hodd, inner_sub_left, real_inner_smul_right]
        ring
      _ = 0 := by
        rw [integral_sub (hw.comp_add_right z) hw, integral_add_right_eq_self, sub_self]
  have ha' (x : X) : (∫ z, A (x,z) ∂μ) = f x * divergence μ K φ x :=
    integral_const_mul (μ := μ) (f x) (trace K φ x)
  have hj' : (fun x => ∫ z, J (x,z) ∂μ) =ᵐ[μ] fun x => ⟪φ x, gradient μ K f x⟫ := by
    filter_upwards [ae_imp_of_ae_restrict h.prod_right_ae] with x hx
    by_cases hmem : x ∈ Ω
    · exact integral_inner (hx hmem) (φ x)
    · simp [J, hsupp _ hmem]
  refine ⟨ha.integral_prod_left.congr (ae_of_all _ ha'), hj.integral_prod_left.congr hj', ?_⟩
  rw [← integral_congr_ae (ae_of_all μ ha'), ← integral_congr_ae hj',
    ← integral_prod _ ha, ← integral_prod _ hj]
  simp only [Pi.add_apply, integral_add ha hjr] at haj
  change (∫ p, A p ∂μ.prod μ) + (∫ p, J (reverseEdge p) ∂μ.prod μ) = 0 at haj
  rw [hr.integral_comp reverseEdge.measurableEmbedding J] at haj
  exact eq_neg_of_add_eq_zero_left haj

end NonLocalLib.Kernel.Translation
