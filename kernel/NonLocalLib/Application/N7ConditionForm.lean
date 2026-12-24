module

public import NonLocalLib.Application.N7
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Group.Integral
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# N7 · Fixed-kernel bounds for the actual stiffness form

Du and Yin, arXiv:1902.08965v1 (2019), (1.1), (1.3)–(1.4) and
(3.3)–(3.4), pp. 2 and 8–9. https://arxiv.org/pdf/1902.08965v1

Over the zero extensions, the translation energy controls the squared
L² norm by a path exiting the bounded physical support. Averaging on a
fixed positive core gives a constant independent of all mesh data.
-/

@[expose] public section

noncomputable section
namespace NonLocalLib.Application.N7.FixedKernel
open MeasureTheory Set Metric
open scoped RealInnerProductSpace

variable {d : ℕ} {R δ γ : ℝ}

/-- Physical coordinates, with Euclidean distance and Lebesgue measure. -/
abbrev Space (d : ℕ) := EuclideanSpace ℝ (Fin d)

/-- Zero-extended bounded test fields. A jump at the boundary is allowed. -/
structure Field (R : ℝ) (f : Space d → ℝ) : Prop where
  measurable : Measurable f
  bounded : ∃ C : ℝ, 0 ≤ C ∧ ∀ x, |f x| ≤ C
  outside : ∀ x, R < ‖x‖ → f x = 0

/-- We only need the nonnegative unit mass and the positive inner core of
the kernel. Radial symmetry and the outer support cutoff are allowed. -/
structure Kernel (δ γ : ℝ) (ρ : Space d → ℝ) : Prop where
  horizon : 0 < δ
  core : 0 < γ
  nonneg : ∀ z, 0 ≤ ρ z
  positive : ∀ z, ‖z‖ < δ / 2 → γ ≤ ρ z
  mass : (∫ z, ρ z) = 1

variable {f g : Space d → ℝ} {ρ : Space d → ℝ}

lemma Kernel.integrable (hk : Kernel δ γ ρ) : Integrable ρ := by
  by_contra h
  exact zero_ne_one ((integral_undef h).symm.trans hk.mass)

lemma Field.integrable (hf : Field R f) : Integrable f := by
  obtain ⟨C, _, hC⟩ := hf.bounded
  have hc : Integrable ((ball (0 : Space d) (R + 1)).indicator fun _ => C) :=
    (integrable_indicator_iff measurableSet_ball).mpr (integrableOn_const measure_ball_lt_top.ne)
  refine hc.mono' hf.measurable.aestronglyMeasurable (Filter.Eventually.of_forall fun x => ?_)
  by_cases hx : x ∈ ball (0 : Space d) (R + 1)
  · rw [Real.norm_eq_abs, Set.indicator_of_mem hx]
    exact hC x
  · have h : R < ‖x‖ := by
      rw [mem_ball, dist_zero_right] at hx
      linarith
    rw [hf.outside x h, norm_zero, Set.indicator_of_notMem hx]

lemma Field.square (hf : Field R f) : Integrable (fun x => f x ^ 2) := by
  obtain ⟨C, _, hC⟩ := hf.bounded
  simp only [sq]
  exact hf.integrable.mul_bdd (c := C) hf.measurable.aestronglyMeasurable
    (Filter.Eventually.of_forall fun x => by simpa only [Real.norm_eq_abs] using hC x)

def massSq (f : Space d → ℝ) := ∫ x, f x ^ 2

lemma massSq_nonneg (f : Space d → ℝ) : 0 ≤ massSq f :=
  integral_nonneg fun _ => sq_nonneg _

/-- A row of the weak form at displacement z. -/
def row (f g : Space d → ℝ) (z : Space d) :=
  ∫ x, (f x - f (x + z)) * g x

/-- The stiffness form, with displacements integrated first as in (1.1). -/
def stiffness (ρ f g : Space d → ℝ) :=
  ∫ x, (∫ z, (f x - f (x + z)) * ρ z) * g x

lemma Field.diff_bound (hf : Field R f) :
    ∃ C : ℝ, ∀ x z : Space d, ‖f x - f (x + z)‖ ≤ C := by
  obtain ⟨B, _, hB⟩ := hf.bounded
  refine ⟨B+B, fun x z => (norm_sub_le _ _).trans ?_⟩
  simpa only [Real.norm_eq_abs] using add_le_add (hB x) (hB (x+z))

lemma row_integrable (hf : Field R f) (hg : Field R g) (z : Space d) :
    Integrable (fun x => (f x - f (x + z)) * g x) := by
  obtain ⟨C, hC⟩ := hf.diff_bound
  exact hg.integrable.bdd_mul (c := C)
    (hf.measurable.sub (hf.measurable.comp (measurable_id.add measurable_const))).aestronglyMeasurable
    (Filter.Eventually.of_forall fun x => hC x z)

lemma form_integrable (hk : Kernel δ γ ρ) (hf : Field R f) (hg : Field R g) :
    Integrable (fun p : Space d × Space d => (f p.1 - f (p.1 + p.2)) * (g p.1 * ρ p.2))
      (volume.prod volume) := by
  obtain ⟨C, hC⟩ := hf.diff_bound
  refine (hg.integrable.mul_prod hk.integrable).bdd_mul (c := C) ?_
    (Filter.Eventually.of_forall fun p => hC p.1 p.2)
  exact ((hf.measurable.comp measurable_fst).sub
    (hf.measurable.comp (measurable_fst.add measurable_snd))).aestronglyMeasurable

lemma row_weight_integrable (hk : Kernel δ γ ρ) (hf : Field R f) (hg : Field R g) :
    Integrable (fun z => row f g z * ρ z) := by
  have h := (form_integrable hk hf hg).integral_prod_right
  simpa only [row, ← mul_assoc, integral_mul_const] using h

theorem stiffness_eq (hk : Kernel δ γ ρ) (hf : Field R f) (hg : Field R g) :
    stiffness ρ f g = ∫ z, row f g z * ρ z := by
  have h := integral_integral_swap (f := fun x z => (f x - f (x + z)) * (g x * ρ z))
    (form_integrable hk hf hg)
  calc
    _ = ∫ x, ∫ z, (f x - f (x + z)) * (g x * ρ z) := by
      simp only [stiffness, ← integral_mul_const, mul_assoc, mul_comm (g _)]
    _ = _ := by rw [h]; simp only [row, ← mul_assoc, integral_mul_const]

lemma row_bound (hf : Field R f) (hg : Field R g) (z : Space d) :
    |row f g z| ≤ massSq f + massSq g := by
  have h := hf.square.comp_add_right z
  have hi : Integrable (fun x => 1/2 * (f x ^ 2 + f (x + z) ^ 2)) :=
    (hf.square.add h).const_mul (1/2 : ℝ)
  calc
    _ ≤ ∫ x, |(f x - f (x + z)) * g x| := abs_integral_le_integral_abs
    _ ≤ ∫ x, 1/2 * (f x ^ 2 + f (x + z) ^ 2) + g x ^ 2 := by
      apply integral_mono (row_integrable hf hg z).abs (hi.add hg.square)
      intro x
      dsimp [Pi.add_apply]
      rw [abs_le]
      constructor
      · nlinarith [sq_nonneg (f x + g x), sq_nonneg (f (x+z) - g x)]
      · nlinarith [sq_nonneg (f x - g x), sq_nonneg (f (x+z) + g x)]
    _ = _ := by
      rw [integral_add hi hg.square,
        integral_const_mul, integral_add hf.square h,
        integral_add_right_eq_self (fun x => f x ^ 2) z]
      unfold massSq
      ring

theorem form_upper (hk : Kernel δ γ ρ) (hf : Field R f) (hg : Field R g) :
    |stiffness ρ f g| ≤ massSq f + massSq g := by
  rw [stiffness_eq hk hf hg]
  refine abs_integral_le_integral_abs.trans ?_
  calc
    _ ≤ ∫ z, (massSq f + massSq g) * ρ z := by
      apply integral_mono (row_weight_integrable hk hf hg).abs (hk.integrable.const_mul _)
      intro z
      dsimp
      rw [abs_mul, abs_of_nonneg (hk.nonneg z)]
      exact mul_le_mul_of_nonneg_right (row_bound hf hg z) (hk.nonneg z)
    _ = _ := by rw [integral_const_mul, hk.mass, mul_one]

def jumpSq (f : Space d → ℝ) (z x : Space d) : ℝ := (f x - f (x + z)) ^ 2

lemma jump_identity (f : Space d → ℝ) (z : Space d) :
    jumpSq f z = fun x => 2 * ((f x - f (x + z)) * f x) + (f (x + z) ^ 2 - f x ^ 2) := by
  funext x
  unfold jumpSq
  ring

lemma jump_integrable (hf : Field R f) (z : Space d) : Integrable (jumpSq f z) := by
  rw [jump_identity]
  exact ((row_integrable hf hf z).const_mul _).add
    ((hf.square.comp_add_right z).sub' hf.square)

lemma jump_energy (hf : Field R f) (z : Space d) :
    (∫ x, jumpSq f z x) = 2 * row f f z := by
  rw [jump_identity, integral_add ((row_integrable hf hf z).const_mul _)
    ((hf.square.comp_add_right z).sub' hf.square),
    integral_sub (hf.square.comp_add_right z) hf.square,
    integral_add_right_eq_self (fun x => f x ^ 2) z, sub_self, add_zero,
    integral_const_mul]
  rfl

lemma row_nonneg (hf : Field R f) (z : Space d) : 0 ≤ row f f z := by
  have h : 0 ≤ ∫ x, jumpSq f z x := integral_nonneg fun _ => sq_nonneg _
  rw [jump_energy hf] at h
  linarith

/-- Escape by an integer number of translations gives a uniform Poincaré
bound at any displacement with sufficiently long total path. -/
lemma separate (hf : Field R f) (z : Space d) (hz : 2 * R < ‖z‖) :
    row f f z = massSq f := by
  apply integral_congr_ae
  refine Filter.Eventually.of_forall fun x => ?_
  by_cases hx : R < ‖x‖
  · simp [hf.outside x hx]
  have hy : R < ‖x + z‖ := by
    have h := norm_sub_le (x + z) x
    rw [add_sub_cancel_left] at h
    linarith
  dsimp
  rw [hf.outside (x + z) hy, sub_zero, sq]

lemma telescope (f : Space d → ℝ) (z x : Space d) (n : ℕ) :
    jumpSq f (n • z) x ≤ n * ∑ i ∈ Finset.range n, jumpSq f z (x + i • z) := by
  let a (i : ℕ) := f (x + i • z)
  have hs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.range n)
    (fun _ => (1 : ℝ)) (fun i => a i - a (i + 1))
  simp only [one_mul, Finset.sum_range_sub' a, one_pow, Finset.sum_const, Finset.card_range,
    nsmul_eq_mul, mul_one] at hs
  simpa only [a, zero_smul, add_zero, succ_nsmul, ← add_assoc, jumpSq] using hs

lemma row_lower (hf : Field R f) (z : Space d) (n : ℕ) (hz : 2 * R < n * ‖z‖) :
    massSq f ≤ (n : ℝ) ^ 2 * row f f z := by
  have hsep : 2 * R < ‖n • z‖ := by
    rw [← Nat.cast_smul_eq_nsmul ℝ, norm_smul, Real.norm_of_nonneg (Nat.cast_nonneg _)]
    exact hz
  have hi (i : ℕ) (_ : i ∈ Finset.range n) :
      Integrable (fun x => jumpSq f z (x + i • z)) :=
    (jump_integrable hf z).comp_add_right _
  have h := integral_mono (jump_integrable hf (n • z))
    ((integrable_finsetSum _ hi).const_mul (n : ℝ)) (fun x => telescope f z x n)
  rw [jump_energy hf, separate hf _ hsep, integral_const_mul,
    integral_finsetSum _ hi] at h
  simp only [integral_add_right_eq_self, jump_energy hf, Finset.sum_const, Finset.card_range,
    nsmul_eq_mul] at h
  linarith

lemma volume_pos (x : Space d) {r : ℝ} (hr : 0 < r) :
    0 < volume.real (ball x r) :=
  ENNReal.toReal_pos (measure_ball_pos volume x hr).ne' measure_ball_lt_top.ne

/-- The lower form bound is common to all zero-extended fields supported in
the same bounded domain. The integration ball is separated from the origin
and lies wholly in the positive core of the fixed kernel. -/
theorem form_lower [NeZero d] (hk : Kernel δ γ ρ) (R : ℝ) :
    ∃ a : ℝ, 0 < a ∧ ∀ f : Space d → ℝ, Field R f →
      a * massSq f ≤ stiffness ρ f f := by
  have hd := hk.horizon
  obtain ⟨v, hv⟩ := exists_ne (0 : Space d)
  let w := (δ / 4 / ‖v‖) • v
  have hw : ‖w‖ = δ / 4 := by
    have hn := norm_pos_iff.mpr hv
    unfold w
    rw [norm_smul, Real.norm_of_nonneg (by positivity),
      div_mul_cancel₀ _ hn.ne']
  have hr : 0 < δ / 8 := by positivity
  obtain ⟨n, hn⟩ := exists_nat_gt (max (2 * R / (δ / 8)) 0)
  have hpos : 0 < (n : ℝ) := (le_max_right _ _).trans_lt hn
  have hfar := (div_lt_iff₀ hr).mp ((le_max_left _ _).trans_lt hn)
  refine ⟨volume.real (ball w (δ/8)) * (γ / (n : ℝ) ^ 2),
    mul_pos (volume_pos w hr) (div_pos hk.core (sq_pos_of_pos hpos)), ?_⟩
  intro f hf
  rw [stiffness_eq hk hf hf]
  calc
    _ = ∫ _z in ball w (δ/8), massSq f / (n : ℝ) ^ 2 * γ := by
      rw [setIntegral_const, smul_eq_mul]
      ring
    _ ≤ ∫ z in ball w (δ/8), row f f z * ρ z := by
      apply setIntegral_mono_on (integrableOn_const measure_ball_lt_top.ne)
        (row_weight_integrable hk hf hf).integrableOn measurableSet_ball
      intro z hz
      rw [mem_ball, dist_eq_norm_sub] at hz
      have hm := abs_norm_sub_norm_le z w
      rw [hw] at hm
      have hl : δ / 8 ≤ ‖z‖ := by linarith [(abs_le.mp hm).1]
      have hu : ‖z‖ < δ / 2 := by linarith [(abs_le.mp hm).2]
      have he := row_lower hf z n (hfar.trans_le (mul_le_mul_of_nonneg_left hl hpos.le))
      have hle : massSq f / (n : ℝ) ^ 2 ≤ row f f z := by
        rw [div_le_iff₀ (sq_pos_of_pos hpos), mul_comm]
        exact he
      exact mul_le_mul hle (hk.positive z hu) hk.core.le (row_nonneg hf z)
    _ ≤ _ := setIntegral_le_integral (row_weight_integrable hk hf hf)
      (Filter.Eventually.of_forall fun z => mul_nonneg (row_nonneg hf z) (hk.nonneg z))

/-! ## Bilinear form of the zero-extended trial functions -/

lemma row_add_left (hf : Field R f) {f' : Space d → ℝ} (hf' : Field R f')
    (hg : Field R g) (z : Space d) :
    row (f + f') g z = row f g z + row f' g z := by
  unfold row
  rw [← integral_add (row_integrable hf hg z) (row_integrable hf' hg z)]
  apply integral_congr_ae
  refine Filter.Eventually.of_forall fun x => ?_
  simp only [Pi.add_apply]
  ring

lemma row_add_right (hf : Field R f) (hg : Field R g)
    {g' : Space d → ℝ} (hg' : Field R g') (z : Space d) :
    row f (g + g') z = row f g z + row f g' z := by
  simp only [row, Pi.add_apply, mul_add]
  exact integral_add (row_integrable hf hg z) (row_integrable hf hg' z)

lemma row_smul_left (a : ℝ) (f g : Space d → ℝ) (z : Space d) :
    row (a • f) g z = a * row f g z := by
  simp only [row, Pi.smul_apply, smul_eq_mul, ← mul_sub, mul_assoc, integral_const_mul]

lemma row_smul_right (a : ℝ) (f g : Space d → ℝ) (z : Space d) :
    row f (a • g) z = a * row f g z := by
  unfold row
  rw [← integral_const_mul]
  apply integral_congr_ae
  refine Filter.Eventually.of_forall fun x => ?_
  simp only [Pi.smul_apply, smul_eq_mul]
  ring

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- Matrix in trial coordinates. Integrability of the actual rows justifies
linearity of the integrals when assembling the stiffness matrix. -/
def formLinear (hk : Kernel δ γ ρ) (A : V →ₗ[ℝ] (Space d → ℝ))
    (hf : ∀ v, Field R (A v)) : V →ₗ[ℝ] V →ₗ[ℝ] ℝ :=
  LinearMap.mk₂ ℝ (fun v w => stiffness ρ (A v) (A w))
    (by
      intro v v' w
      rw [stiffness_eq hk (hf _) (hf _), stiffness_eq hk (hf _) (hf _),
        stiffness_eq hk (hf _) (hf _),
        ← integral_add (row_weight_integrable hk (hf v) (hf w))
          (row_weight_integrable hk (hf v') (hf w)), map_add]
      simp only [row_add_left (hf v) (hf v') (hf w), add_mul])
    (by
      intro a v w
      rw [stiffness_eq hk (hf _) (hf _), stiffness_eq hk (hf _) (hf _), map_smul]
      simp only [row_smul_left, mul_assoc, integral_const_mul, smul_eq_mul])
    (by
      intro v w w'
      rw [stiffness_eq hk (hf _) (hf _), stiffness_eq hk (hf _) (hf _),
        stiffness_eq hk (hf _) (hf _),
        ← integral_add (row_weight_integrable hk (hf v) (hf w))
          (row_weight_integrable hk (hf v) (hf w')), map_add]
      simp only [row_add_right (hf v) (hf w) (hf w'), add_mul])
    (by
      intro a v w
      rw [stiffness_eq hk (hf _) (hf _), stiffness_eq hk (hf _) (hf _), map_smul]
      simp only [row_smul_right, mul_assoc, integral_const_mul, smul_eq_mul])

lemma formLinear_apply (hk : Kernel δ γ ρ) (A : V →ₗ[ℝ] (Space d → ℝ))
    (hf : ∀ v, Field R (A v)) (v w : V) :
    formLinear hk A hf v w = stiffness ρ (A v) (A w) := rfl

lemma bilinear_bound (hk : Kernel δ γ ρ) (A : V →ₗ[ℝ] (Space d → ℝ))
    (hf : ∀ v, Field R (A v)) (B : ℝ)
    (upper : ∀ v, massSq (A v) ≤ B * ‖v‖ ^ 2) (v w : V) :
    ‖formLinear hk A hf v w‖ ≤ (2 * B) * ‖v‖ * ‖w‖ := by
  by_cases hv : v = 0
  · simp [hv]
  by_cases hw : w = 0
  · simp [hw]
  have h : |formLinear hk A hf (‖w‖ • v) (‖v‖ • w)| ≤
      B * ‖‖w‖ • v‖ ^ 2 + B * ‖‖v‖ • w‖ ^ 2 :=
    (form_upper hk (hf _) (hf _)).trans (add_le_add (upper _) (upper _))
  rw [map_smul, map_smul, LinearMap.smul_apply, smul_eq_mul, smul_eq_mul, abs_mul, abs_mul,
    norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_norm, abs_norm] at h
  rw [Real.norm_eq_abs]
  apply le_of_mul_le_mul_left _ (mul_pos (norm_pos_iff.mpr hw) (norm_pos_iff.mpr hv))
  linarith

/-- The original integral linear operator (1.1) in y coordinates. -/
def diffusion (ρ f : Space d → ℝ) (x : Space d) : ℝ :=
  ∫ y, (f y - f x) * ρ (y - x)

/-- The bilinear form gives the paper's stiffness entry, including the sign.
The test function is zero on the exterior. -/
theorem stiffness_entry (ρ f g : Space d → ℝ) {s : Set (Space d)}
    (hs : MeasurableSet s) (hg : ∀ x ∉ s, g x = 0) :
    stiffness ρ f g = -(∫ x in s, diffusion ρ f x * g x) := by
  rw [← integral_indicator hs, ← integral_neg]
  apply integral_congr_ae
  refine Filter.Eventually.of_forall fun x => ?_
  dsimp
  by_cases hx : x ∈ s
  · rw [Set.indicator_of_mem hx, diffusion, ← integral_add_left_eq_self
      (fun y => (f y - f x) * ρ (y - x)) x, ← neg_mul, ← integral_neg]
    simp only [add_sub_cancel_left, ← neg_mul, neg_sub]
  · simp [hx, hg x hx]

#print axioms form_upper
#print axioms form_lower
#print axioms bilinear_bound
#print axioms stiffness_entry

end NonLocalLib.Application.N7.FixedKernel
