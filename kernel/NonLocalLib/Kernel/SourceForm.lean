module

public import NonLocalLib.Kernel.BondInverse
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Volume constraints with the first endpoint restricted

Use the complete graph of the zero extension, but project its gradient
onto bonds starting inside the source region when forming the operator.
This counts each bond entering from outside exactly as prescribed by
the one-sided integral. Using the full graph form would instead count
both orientations at the boundary.
-/

@[expose] public section

noncomputable section

open MeasureTheory Module Set Filter Metric
open scoped Classical RealInnerProductSpace

namespace NonLocalLib.Kernel.SourceForm

open BondScale BondGraph Isotropic

section Mask

variable {D : Type*} [MeasurableSpace D] {μ : Measure D} {A : Set D}

def restrictLinear (m : MeasurableSet A) : Lp ℝ 2 μ →ₗ[ℝ] Lp ℝ 2 μ where
  toFun x := ((Lp.memLp x).indicator m.nullMeasurableSet).toLp _
  map_add' x y := by
    let h (v : Lp ℝ 2 μ) := (Lp.memLp v).indicator m.nullMeasurableSet
    apply MemLp.toLp_congr (h (x + y)) ((h x).add (h y))
    filter_upwards [Lp.coeFn_add x y] with z hz
    by_cases a : z ∈ A
    · rw [Pi.add_apply, indicator_of_mem a, indicator_of_mem a, indicator_of_mem a, hz,
        Pi.add_apply]
    · rw [Pi.add_apply, indicator_of_notMem a, indicator_of_notMem a,
        indicator_of_notMem a, zero_add]
  map_smul' c x := by
    let h (v : Lp ℝ 2 μ) := (Lp.memLp v).indicator m.nullMeasurableSet
    apply MemLp.toLp_congr (h (c • x)) ((h x).const_smul c)
    filter_upwards [Lp.coeFn_smul c x] with z hz
    by_cases a : z ∈ A
    · rw [Pi.smul_apply, indicator_of_mem a, indicator_of_mem a, hz, Pi.smul_apply]
    · rw [Pi.smul_apply, indicator_of_notMem a, indicator_of_notMem a, smul_zero]

def mask (m : MeasurableSet A) : Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ :=
  (restrictLinear m).mkContinuous 1 fun x => by
    rw [one_mul]
    apply Lp.norm_le_norm_of_ae_le
    filter_upwards [((Lp.memLp x).indicator m.nullMeasurableSet).coeFn_toLp] with z hz
    change ‖((Lp.memLp x).indicator m.nullMeasurableSet).toLp _ z‖ ≤ _
    rw [hz]
    by_cases a : z ∈ A
    · rw [indicator_of_mem a]
    · rw [indicator_of_notMem a, norm_zero]
      exact norm_nonneg _

theorem mask_ae (m : MeasurableSet A) (x : Lp ℝ 2 μ) :
    ⇑(mask m x) =ᵐ[μ] A.indicator ⇑x :=
  ((Lp.memLp x).indicator m.nullMeasurableSet).coeFn_toLp

end Mask

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {Ω : Set E} {u v : E → ℝ} {k : ℝ → ℝ} {δ : ℝ}

local notation "ν" => Measure.prod (volume : Measure E) (volume : Measure E)
local notation "X" => Lp ℝ 2 (volume : Measure E)
local notation "Y" => Lp ℝ 2 (Measure.prod (volume : Measure E) (volume : Measure E))

def sourceBilinear (Ω : Set E) (k : ℝ → ℝ) (δ : ℝ) (u v : E → ℝ) :=
  ∫ x in Ω, ∫ y in ball x δ,
    scaled (finrank ℝ E) k δ ‖y - x‖ * ((u y - u x) * (v y - v x))

theorem diagonal (Ω : Set E) (k : ℝ → ℝ) (δ : ℝ) (u : E → ℝ) :
    sourceBilinear Ω k δ u u = ballForm Ω u k δ := by
  simp only [sourceBilinear, ballForm, scaled, sq]

def starts (Ω : Set E) := {z : E × E | z.2 ∈ Ω}

omit [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [BorelSpace E] in
theorem starts_measurable (s : MeasurableSet Ω) : MeasurableSet (starts Ω) :=
  measurable_snd s

def paired (Ω : Set E) (k : ℝ → ℝ) (δ : ℝ) (u v : E → ℝ) :=
  (starts Ω).indicator (fun z => gradient univ k δ u z * gradient univ k δ v z)

theorem paired_integrable (s : MeasurableSet Ω) (p : Profile E k) (h : 0 < δ)
    (hu : Square u) (hv : Square v) (fu : FiniteEnergy univ u k δ)
    (fv : FiniteEnergy univ v k δ) : Integrable (paired Ω k δ u v) ν := by
  apply Integrable.indicator _ (starts_measurable s)
  exact ((finite_iff_gradient MeasurableSet.univ p h hu).mp fu).integrable_mul
    ((finite_iff_gradient MeasurableSet.univ p h hv).mp fv)

theorem density_integrable (s : MeasurableSet Ω) (p : Profile E k) (h : 0 < δ)
    (hu : Square u) (fu : FiniteEnergy univ u k δ) : Integrable (density Ω u k δ) := by
  apply (paired_integrable s p h hu hu fu fu).integral_prod_left.congr
  filter_upwards with z
  rw [density, source, ← integral_const_mul, ← integral_indicator s]
  apply integral_congr_ae
  filter_upwards with x
  by_cases hx : x ∈ Ω <;> simp [paired, starts, hx, gradient_product p h, increment, sq]

theorem source_integral (s : MeasurableSet Ω) (p : Profile E k) (h : 0 < δ)
    (hu : Square u) (hv : Square v) (fu : FiniteEnergy univ u k δ)
    (fv : FiniteEnergy univ v k δ) :
    sourceBilinear Ω k δ u v = ∫ z, paired Ω k δ u v z ∂ν := by
  have hi := paired_integrable s p h hu hv fu fv
  have hi' : Integrable (Function.uncurry (fun z x => paired Ω k δ u v (z, x))) ν := hi
  rw [integral_prod _ hi, integral_integral_swap hi', sourceBilinear, ← integral_indicator s]
  apply integral_congr_ae
  filter_upwards with x
  by_cases hx : x ∈ Ω
  · rw [indicator_of_mem hx, ← integral_indicator measurableSet_ball]
    conv_lhs => rw [← integral_add_left_eq_self _ x]
    have no : ∀ᵐ z ∂(volume : Measure E), ‖z‖ ≠ δ := by
      rw [ae_iff]
      simp only [ne_eq, not_not]
      simpa only [sphere, dist_zero_right] using
        Measure.addHaar_sphere_of_ne_zero volume (0 : E) h.ne'
    apply integral_congr_ae
    filter_upwards [no] with z hz
    have d : dist (x + z) x = ‖z‖ := by rw [dist_eq_norm, add_sub_cancel_left]
    rcases lt_or_gt_of_ne hz with near | far
    · rw [indicator_of_mem (mem_ball.mpr (d.trans_lt near))]
      simp [paired, starts, hx, gradient_product p h, increment]
    · rw [indicator_of_notMem (mt mem_ball.mp (show ¬ dist (x + z) x < δ by rw [d]; exact far.not_gt))]
      simp [paired, starts, hx, gradient_product p h, scaled,
        p.cutoff _ ((one_lt_div h).mpr far)]
  · simp [paired, starts, hx]

/-- The finite source energy condition in displacement coordinates. -/
structure Trial (Ω : Set E) (k : ℝ → ℝ) (δ : ℝ) (u : E → ℝ) : Prop where
  square : Square u
  outside : ∀ x ∉ Ω, u x = 0
  finite : Integrable (density Ω u k δ)

/-- The physical weak equation with a zero exterior value. -/
structure Solution (Ω : Set E) (k : ℝ → ℝ) (δ : ℝ) (f u : E → ℝ) : Prop
    extends Trial Ω k δ u where
  weak : ∀ v, Trial Ω k δ v → sourceBilinear Ω k δ u v = ∫ x in Ω, f x * v x

theorem trial_iff {a c : ℝ} (core : Core k a c) (s : MeasurableSet Ω)
    (p : Profile E k) (h : 0 < δ) :
    Trial Ω k δ u ↔ Admissible univ Ω False k δ u :=
  ⟨fun hu => ⟨hu.square, hu.outside, False.elim,
      (exterior_compare s hu.square hu.outside core p.measurable h hu.finite).1⟩,
    fun hu => ⟨hu.square, hu.outside, density_integrable s p h hu.square hu.finite⟩⟩

def sourceField (s : MeasurableSet Ω) (finite : volume Ω ≠ ⊤) (k : ℝ → ℝ) (δ : ℝ) :
    space univ Ω False finite k δ →L[ℝ] Y :=
  (mask (starts_measurable s)).comp (field _)

def sourceOperator (s : MeasurableSet Ω) (finite : volume Ω ≠ ⊤) (k : ℝ → ℝ) (δ : ℝ) :
    space univ Ω False finite k δ →L[ℝ] space univ Ω False finite k δ →L[ℝ] ℝ :=
  (Variational.pivotLoad (sourceField s finite k δ)).comp (sourceField s finite k δ)

variable {finite : volume Ω ≠ ⊤}

theorem source_apply (s : MeasurableSet Ω) (p : Profile E k) (h : 0 < δ)
    {a b : space univ Ω False finite k δ}
    (hu : Admissible univ Ω False k δ u) (hv : Admissible univ Ω False k δ v)
    (au : ⇑(observe _ a) =ᵐ[volume] u) (bv : ⇑(observe _ b) =ᵐ[volume] v) :
    sourceOperator s finite k δ a b = sourceBilinear Ω k δ u v := by
  change ⟪mask (starts_measurable s) (field _ a), mask (starts_measurable s) (field _ b)⟫ = _
  rw [L2.inner_def, source_integral s p h hu.square hv.square hu.finite hv.finite]
  apply integral_congr_ae
  filter_upwards [field_eq a au, field_eq b bv, mask_ae (starts_measurable s) (field _ a),
    mask_ae (starts_measurable s) (field _ b)] with z ha hb h₁ h₂
  rw [h₁, h₂, Real.inner_apply, paired]
  by_cases hx : z ∈ starts Ω
  · rw [indicator_of_mem hx, indicator_of_mem hx, indicator_of_mem hx, ha, hb, mul_comm]
  · rw [indicator_of_notMem hx, indicator_of_notMem hx, indicator_of_notMem hx, zero_mul]

theorem source_equivalence {a c : ℝ} (core : Core k a c)
    (s : MeasurableSet Ω) (p : Profile E k) (h : 0 < δ)
    (v : space univ Ω False finite k δ) :
    sourceOperator s finite k δ v v ≤ operator _ v v ∧
      operator _ v v ≤ 2 * sourceOperator s finite k δ v v := by
  obtain ⟨u, hu, eq⟩ := to_admissible MeasurableSet.univ s p h v
  have i := density_integrable s p h hu.square hu.finite
  rw [form_apply MeasurableSet.univ p h hu hu eq eq, BondScale.diagonal,
    ← energy_eq_form MeasurableSet.univ hu.square core p.measurable h hu.finite,
    source_apply s p h hu hu eq eq, diagonal,
    ← exterior_eq_ballForm s hu.square core p.measurable p.cutoff h i]
  refine ⟨?_, (exterior_compare s hu.square hu.outside core p.measurable h i).2⟩
  apply integral_mono i hu.finite
  intro z
  apply mul_le_mul_of_nonneg_left _ (scaled_pos p h z)
  have full := hu.square.integrable MeasurableSet.univ z
  unfold source shift
  simp only [increment, mem_univ, and_self, ↓reduceIte] at full ⊢
  exact setIntegral_le_integral full (Eventually.of_forall fun _ => sq_nonneg _)

end NonLocalLib.Kernel.SourceForm
