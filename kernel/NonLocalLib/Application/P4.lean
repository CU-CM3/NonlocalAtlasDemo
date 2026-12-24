module

public import NonLocalLib.Kernel.Coercivity
public import NonLocalLib.Kernel.Interaction
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# P4 · Steps in the volume-constrained peridynamic Navier estimates

Du, Gunzburger, Lehoucq and Zhou, Journal of Elasticity 113 (2013),
Appendix A.2. The conditions below isolate several arguments from the
geometric and functional-analytic problems of verifying their inputs.
-/

@[expose] public section

open NonLocalLib.Kernel MeasureTheory Function
open scoped RealInnerProductSpace

noncomputable section

namespace NonLocalLib.Application.P4

section Normalization

variable {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X]

/-- Second-moment density. The body measure includes its interaction region. -/
def momentDensity (ω : X → X → ℝ) (x y : X) : ℝ := dist x y ^ 2 * ω x y

def moment (μ : Measure X) (ω : X → X → ℝ) (x : X) : ℝ :=
  (∫ y, momentDensity ω x y ∂μ) / 3

-- claim: P4-result-3@1
/-- Appendix A.2, Lemma 3. On a compact body, positive mass and continuity
of the cone moments give a uniform lower bound for the full second moment
and a bound for the absolute value of the quotient defining τ. Integrability,
cone nondegeneracy, cone-moment continuity and a uniform bound on σ are
assumed here. Deriving them from the paper's geometric assumptions remains. -/
theorem normalization [CompactSpace X] (μ : Measure X) (ω : X → X → ℝ)
    (cone : X → Set X) (hp : ∀ x y, 0 ≤ ω x y)
    (hi : ∀ x, Integrable (momentDensity ω x) μ)
    (hs : ∀ x, 0 < μ (support (momentDensity ω x) ∩ cone x))
    (hc : Continuous (fun x => (∫ y in cone x, momentDensity ω x y ∂μ) / 3))
    (σ τ : X → ℝ) {M : ℝ} (hσ : ∀ x, |σ x| ≤ M)
    (hτ : ∀ x, τ x = σ x / moment μ ω x ^ 2) :
    ∃ c > 0, ∀ x, c ≤ moment μ ω x ∧ |τ x| ≤ M / c ^ 2 := by
  have hn : ∀ x y, 0 ≤ momentDensity ω x y :=
    fun x y => mul_nonneg (sq_nonneg _) (hp x y)
  have hpos : ∀ x, 0 < (∫ y in cone x, momentDensity ω x y ∂μ) / 3 := by
    intro x
    exact div_pos ((setIntegral_pos_iff_support_of_nonneg_ae
      (ae_of_all _ (hn x)) (hi x).integrableOn).mpr (hs x)) (by positivity)
  obtain ⟨c, hc, h⟩ := Coercivity.uniform_positive hc hpos
  refine ⟨c, hc, fun x => ?_⟩
  have hm : c ≤ moment μ ω x := (h x).trans
    (div_le_div_of_nonneg_right (setIntegral_le_integral (hi x) (ae_of_all _ (hn x)))
      (by positivity))
  refine ⟨hm, ?_⟩
  rw [hτ, abs_div, abs_of_nonneg (sq_nonneg (moment μ ω x))]
  exact div_le_div₀ ((abs_nonneg _).trans (hσ x)) (hσ x) (by positivity)
    (pow_le_pow_left₀ hc.le hm 2)

#print axioms normalization

end Normalization

section Matrix

variable {X E : Type*} [TopologicalSpace X] [CompactSpace X]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

-- claim: P4-result-4@1
/-- Appendix A.2, Lemma 5, after the quadratic decomposition of (29).
The proof derives uniform upper, lower and two-sided inverse bounds on a
compact parameter space from continuous P and pointwise quadratic comparisons
for A₁, A₂, A₃. It does not derive those comparisons or continuity from
the influence function or the cone condition. -/
theorem matrixBounds (P A₁ A₂ A₃ : X → E →L[ℝ] E) (hP : Continuous P)
    (hsplit : ∀ x v, ⟪P x v, v⟫ =
      2 * ⟪A₃ x v, v⟫ + ⟪A₁ x v, v⟫ - ⟪A₂ x v, v⟫)
    (h₁ : ∀ x v, 0 ≤ ⟪A₁ x v, v⟫)
    (h₂ : ∀ x v, ⟪A₂ x v, v⟫ ≤ ⟪A₃ x v, v⟫)
    (h₃ : ∀ x v, v ≠ 0 → 0 < ⟪A₃ x v, v⟫) :
    ∃ c > 0, ∃ M : ℝ, ∀ x, ‖P x‖ ≤ M ∧ (∀ v, c * ‖v‖ ^ 2 ≤ ⟪P x v, v⟫) ∧
      ∃ S : E →L[ℝ] E, (∀ v, S (P x v) = v) ∧ (∀ v, P x (S v) = v) ∧ ‖S‖ ≤ 1 / c := by
  have hp : ∀ x v, v ≠ 0 → 0 < ⟪P x v, v⟫ := by
    intro x v hv
    linarith [hsplit x v, h₁ x v, h₂ x v, h₃ x v hv]
  obtain ⟨c, hc, h⟩ := Coercivity.uniform_quadratic hP hp
  obtain ⟨M, hM⟩ := (isCompact_range hP).isBounded.exists_norm_le
  exact ⟨c, hc, M, fun x => ⟨hM _ ⟨x, rfl⟩, h x, Coercivity.inverse hc (h x)⟩⟩

#print axioms matrixBounds

end Matrix

section Korn

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

-- claim: P4-result-5@1
/-- Appendix A.2, Lemma 6, compactness step in (31). On a complete
displacement space a coercive principal form plus a compact perturbation
has a uniform energy lower bound if it has no nonpositive modes. The proof
constructs this bound without assuming a spectral gap. Building the actual
constrained or quotient space, proving kernel compactness from (32), and
excluding rigid motions in that space are separate requirements. -/
theorem korn (P A : E →L[ℝ] E →L[ℝ] ℝ) (hP : IsCoercive P)
    (hA : IsCompactOperator A) (hpos : ∀ v, v ≠ 0 → 0 < (P + A) v v) :
    ∃ c > 0, ∀ v, c * ‖v‖ ≤ Real.sqrt ((P + A) v v) := by
  obtain ⟨d, hd, h⟩ := Coercivity.of_compact_add hP hA hpos
  refine ⟨Real.sqrt d, Real.sqrt_pos.2 hd, fun v => ?_⟩
  have hh := Real.sqrt_le_sqrt (h v)
  rwa [mul_assoc, ← sq, Real.sqrt_mul hd.le, Real.sqrt_sq (norm_nonneg _)] at hh

#print axioms korn

end Korn

section Upper

open Interaction

variable {X E : Type*} [MeasurableSpace X] [NormedAddCommGroup E]
    {μ : Measure X} [SFinite μ]

/-- One row of the squared projected jump and its weighted average. -/
def strain (μ : Measure X) (w j : X → X → ℝ) (x : X) : ℝ :=
  ∫ y, w x y * j x y ^ 2 ∂μ

def dilation (μ : Measure X) (w j d : X → X → ℝ) (x : X) : ℝ :=
  ∫ y, w x y * (j x y * d x y) ∂μ

-- claim: P4-result-6@1
/-- Appendix A.2, Lemma 7, squared upper estimate. For a projected jump
j dominated by the displacement jump and a weighted average with factor d,
the two energy terms are bounded with an explicit constant. This version
assumes a symmetric weight, uniform row and second-moment bounds and the
displayed integrability. Identifying j and d with the paper's traces and
deriving all bounds from its constitutive hypotheses remain separate. -/
theorem energyUpper (u : X → E) (η σ : X → ℝ) (w j d : X → X → ℝ)
    {H S D M : ℝ} (hH : 0 ≤ H) (hS : 0 ≤ S) (hD : 0 < D)
    (hη : ∀ x, η x ≤ H) (hσ : ∀ x, σ x ≤ S)
    (hs : ∀ x y, w y x = w x y) (hp : ∀ x y, 0 ≤ w x y)
    (hm : ∀ᵐ x ∂μ, net μ w x ≤ M) (hd : ∀ᵐ x ∂μ, strain μ w d x ≤ D)
    (hj : ∀ x y, |j x y| ≤ ‖u x - u y‖)
    (hu : Integrable (fun x => ‖u x‖ ^ 2) μ)
    (hw : Integrable (fun z : X × X => w z.1 z.2 * ‖u z.1‖ ^ 2) (μ.prod μ))
    (he : Integrable (fun z : X × X => w z.1 z.2 * j z.1 z.2 ^ 2) (μ.prod μ))
    (hg : Integrable (fun z : X × X => w z.1 z.2 * d z.1 z.2 ^ 2) (μ.prod μ))
    (ha : Integrable (fun z : X × X => w z.1 z.2 * (j z.1 z.2 * d z.1 z.2)) (μ.prod μ))
    (hi : Integrable (fun x => η x * strain μ w j x + σ x * dilation μ w j d x ^ 2) μ) :
    (∫ x, η x * strain μ w j x + σ x * dilation μ w j d x ^ 2 ∂μ) ≤
      (H + S * D) * (4 * M) * ∫ x, ‖u x‖ ^ 2 ∂μ := by
  have hr : Integrable (strain μ w j) μ := he.integral_prod_left
  calc
    _ ≤ ∫ x, (H + S * D) * strain μ w j x ∂μ := by
      apply integral_mono_ae hi (hr.const_mul _)
      filter_upwards [hd, he.prod_right_ae, hg.prod_right_ae, ha.prod_right_ae] with x hx h₁ h₂ h₃
      have hpos : 0 ≤ strain μ w j x :=
        integral_nonneg fun y => mul_nonneg (hp x y) (sq_nonneg _)
      have hq : dilation μ w j d x ^ 2 ≤ D * strain μ w j x :=
        weighted_square_bound (f := j x) (g := d x) hD (hp x) h₁ h₂ h₃ hx
      refine (add_le_add (mul_le_mul_of_nonneg_right (hη x) hpos)
        ((mul_le_mul_of_nonneg_right (hσ x) (sq_nonneg _)).trans
          (mul_le_mul_of_nonneg_left hq hS))).trans_eq ?_
      ring
    _ ≤ _ := by
      rw [integral_const_mul, mul_assoc (H + S * D)]
      exact mul_le_mul_of_nonneg_left (jump_bound hs hp hm hj hu hw he)
        (add_nonneg hH (mul_nonneg hS hD.le))

#print axioms energyUpper

end Upper

end NonLocalLib.Application.P4
