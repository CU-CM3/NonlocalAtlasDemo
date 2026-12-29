module

public import NonLocalLib.Application.P4Moments
public import NonLocalLib.Kernel.PhaseGap
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# P4 · A two-sided comparison for the scalar energy density

The splitting retains both terms of (18). Use the positive moduli
instead of imposing a sign on the difference σ in (13a).
-/

@[expose] public section
noncomputable section

namespace NonLocalLib.Application.P4.Body

open MeasureTheory Filter Topology Set Metric
open scoped ENNReal NNReal RealInnerProductSpace

/-! ## The actual directional trace and material data -/

section

variable {s : Set V} {w : V → V → ℝ} {κ η : V → ℝ} {u v : V → V}

/-- Volume on the union of the elastic body and its interaction region. -/
abbrev dom (s : Set V) := (volume : Measure V).restrict s

/-- Measurable coefficients of (18). The influence field can be extended
by zero off the body squared. No assumption on the sign of σ is made. -/
structure Material (s : Set V) (w : V → V → ℝ) (κ η : V → ℝ) where
  r : ℝ
  l : ℝ
  M : ℝ
  k₀ : ℝ
  k₁ : ℝ
  a₀ : ℝ
  a₁ : ℝ
  rows : Rows s w r l M
  kp : 0 < k₀
  ap : 0 < a₀
  bulk : ∀ x ∈ s, κ x ∈ Icc k₀ k₁
  shear : ∀ x ∈ s, η x ∈ Icc a₀ a₁
  nn : ∀ x y, 0 ≤ w x y
  symm : ∀ x y, w y x = w x y
  weight : AEStronglyMeasurable (fun z : V × V => w z.1 z.2) ((dom s).prod (dom s))
  kb : AEStronglyMeasurable κ (dom s)
  ea : AEStronglyMeasurable η (dom s)

/-- (7b), (10), trace of the pointwise displacement difference tensor.
At coincident points it is zero. -/
def projected (u : V → V) (x y : V) : ℝ :=
  ⟪u y - u x, (dist x y)⁻¹ • (y-x)⟫

/-- Trace of the weighted adjoint (8b) with the normalization (10). -/
def trace (s : Set V) (w : V → V → ℝ) (u : V → V) (x : V) : ℝ :=
  dilation (dom s) w (projected u) dist x / moment (dom s) w x

/-- The two row terms of (18), evaluated at the same displacement. -/
def density (s : Set V) (w : V → V → ℝ) (κ η : V → ℝ) (u : V → V) (x : V) : ℝ :=
  η x * strain (dom s) w (projected u) x + sigma s w κ η x * trace s w u x ^ 2

def energy (s : Set V) (w : V → V → ℝ) (κ η : V → ℝ) (u : V → V) : ℝ :=
  ∫ x in s, density s w κ η u x

/-- Finiteness of the actual squared longitudinal jump on almost every row. -/
def FiniteRows (s : Set V) (w : V → V → ℝ) (u : V → V) : Prop :=
  ∀ᵐ x ∂dom s, Integrable (fun y => w x y * projected u x y ^ 2) (dom s)

def squared (s : Set V) (u : V → V) := ∫ x in s, ‖u x‖ ^ 2

def longitudinal (s : Set V) (w : V → V → ℝ) (u : V → V) :=
  ∫ x in s, strain (dom s) w (projected u) x

theorem projected_dist (u : V → V) (x y : V) :
    projected u x y * dist x y = ⟪u y - u x, y - x⟫ := by
  by_cases h : x = y
  · simp [h]
  have hz := dist_ne_zero.mpr h
  rw [projected, real_inner_smul_right]
  field_simp

theorem projected_bound (u : V → V) (x y : V) : |projected u x y| ≤ ‖u x - u y‖ := by
  by_cases h : x = y
  · simp [projected,h]
  have hz := dist_ne_zero.mpr h
  have he : ‖(dist x y)⁻¹ • (y-x)‖ = 1 := by
    rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (by positivity : 0 ≤ (dist x y)⁻¹),
      ← dist_eq_norm,dist_comm y x,inv_mul_cancel₀ hz]
  have hs : projected u x y ^ 2 ≤ ‖u y - u x‖ ^ 2 :=
    Kernel.PhaseField.projection_square he _
  rw [norm_sub_rev]
  exact (sq_le_sq.mp hs).trans (le_of_eq (abs_of_nonneg (norm_nonneg _)))

theorem projected_meas {μ : Measure V} [SFinite μ] (hu : AEStronglyMeasurable u μ) :
    AEStronglyMeasurable (fun z : V × V => projected u z.1 z.2) (μ.prod μ) := by
  apply (hu.comp_snd.sub hu.comp_fst).inner
  exact (((measurable_fst.dist measurable_snd).inv).smul
    (measurable_snd.sub measurable_fst)).aestronglyMeasurable

theorem projected_row_meas {μ : Measure V} (hu : AEStronglyMeasurable u μ) (x : V) :
    AEStronglyMeasurable (projected u x) μ := by
  apply (hu.sub aestronglyMeasurable_const).inner
  exact (((measurable_const.dist measurable_id).inv).smul
    (measurable_id.sub measurable_const)).aestronglyMeasurable

theorem strain_nonneg (H : Material s w κ η) (u : V → V) (x : V) :
    0 ≤ strain (dom s) w (projected u) x :=
  integral_nonneg fun y => mul_nonneg (H.nn x y) (sq_nonneg _)

#print axioms projected_dist
#print axioms projected_bound
#print axioms projected_meas
#print axioms projected_row_meas
#print axioms strain_nonneg

end

/-! ## Two-sided estimates despite the possible negative coefficient -/

section

variable {s : Set V} {w : V → V → ℝ} {κ η : V → ℝ} {u v : V → V}

/-- The mixed first moment is genuinely integrable, from the two squares. -/
theorem mixed_row (H : Material s w κ η) (hu : AEStronglyMeasurable u (dom s))
    {x : V} (hx : x ∈ s)
    (he : Integrable (fun y => w x y * projected u x y ^ 2) (dom s)) :
    Integrable (fun y => w x y * (projected u x y * dist x y)) (dom s) := by
  refine (he.add (H.rows.second hx)).mono' ((H.rows.square x hx).aestronglyMeasurable.mul
    ((projected_row_meas hu x).mul (measurable_const.dist measurable_id).aestronglyMeasurable)) ?_
  filter_upwards with y
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (H.nn x y)]
  change _ ≤ w x y * projected u x y ^ 2 + dist x y ^ 2 * w x y
  rw [mul_comm (dist x y ^ 2),← mul_add]
  apply mul_le_mul_of_nonneg_left _ (H.nn x y)
  rw [abs_mul]
  nlinarith [sq_nonneg (|projected u x y|-|dist x y|),
    sq_abs (projected u x y), sq_abs (dist x y)]

/-- The exact weighted Cauchy bound. In particular cancellation in the
coefficient σ cannot destroy the longitudinal lower estimate. -/
theorem trace_control (H : Material s w κ η) (hu : AEStronglyMeasurable u (dom s))
    {x : V} (hx : x ∈ s)
    (he : Integrable (fun y => w x y * projected u x y ^ 2) (dom s)) :
    moment (dom s) w x * trace s w u x ^ 2 ≤
      3 * strain (dom s) w (projected u) x := by
  have hd : (fun y => w x y * dist x y ^ 2) = momentDensity w x :=
    funext fun y => mul_comm ..
  have hv : Integrable (fun y => w x y * dist x y ^ 2) (dom s) :=
    hd.symm ▸ H.rows.second hx
  obtain ⟨c,hc,h⟩ := H.rows.lower
  have hp : 0 < moment (dom s) w x := hc.trans_le (h x hx)
  have hs : (∫ y, w x y * dist x y ^ 2 ∂dom s) ≤ 3 * moment (dom s) w x := by
    rw [hd,moment]
    exact le_of_eq (by ring)
  have bound : dilation (dom s) w (projected u) dist x ^ 2 ≤
      3 * moment (dom s) w x * strain (dom s) w (projected u) x :=
    Kernel.Interaction.weighted_square_bound (by positivity) (H.nn x) he hv
      (mixed_row H hu hx he) hs
  rw [trace,div_pow,← mul_div_assoc,div_le_iff₀ (sq_pos_of_pos hp)]
  nlinarith only [mul_le_mul_of_nonneg_left bound hp.le]

theorem density_split (s : Set V) (w : V → V → ℝ) (κ η : V → ℝ) (u : V → V) (x : V) :
    density s w κ η u x =
      η x * (strain (dom s) w (projected u) x -
        moment (dom s) w x * trace s w u x ^ 2 / 3) + κ x * trace s w u x ^ 2 := by
  unfold density sigma
  ring

theorem compare_row {a k m Q T L H K c : ℝ}
    (hc : 0 < c) (hm : c ≤ m) (hL : 0 ≤ L)
    (ha : a ∈ Icc L H) (hk : k ≤ K) (hK : 0 ≤ K)
    (h : L * m ≤ 3 * k) (ht : m * T ^ 2 ≤ 3 * Q) :
    L * Q ≤ a * (Q - m * T ^ 2 / 3) + k * T ^ 2 ∧
      a * (Q - m * T ^ 2 / 3) + k * T ^ 2 ≤ (H + K * (3 / c)) * Q := by
  have hB : 0 ≤ Q - m * T ^ 2 / 3 := by linarith
  have hm' : 0 ≤ m := hc.le.trans hm
  have hu : T ^ 2 ≤ 3 / c * Q := by
    rw [div_mul_eq_mul_div,le_div_iff₀ hc]
    linarith [mul_le_mul_of_nonneg_right hm (sq_nonneg T)]
  constructor
  · nlinarith only [mul_le_mul_of_nonneg_right ha.1 hB,
      mul_le_mul_of_nonneg_right h (sq_nonneg T)]
  · have hh := mul_le_mul ha.2
      (show Q - m * T ^ 2 / 3 ≤ Q by exact sub_le_self _ (by positivity))
      hB (hL.trans (ha.1.trans ha.2))
    nlinarith only [hh,mul_le_mul_of_nonneg_right hk (sq_nonneg T),
      mul_le_mul_of_nonneg_left hu hK]

#print axioms mixed_row
#print axioms trace_control
#print axioms density_split
#print axioms compare_row

end

/-! ## Uniform comparison for the exact row energy -/

section

variable {s : Set V} {w : V → V → ℝ} {κ η : V → ℝ} {u v : V → V}

/-- Membership requires actual integrals, precluding the default value
of the integral of a nonintegrable function. -/
structure EnergyClass (s : Set V) (w : V → V → ℝ) (κ η : V → ℝ) (u : V → V) : Prop where
  meas : AEStronglyMeasurable u (dom s)
  rows : FiniteRows s w u
  finite : Integrable (density s w κ η u) (dom s)

theorem strain_meas (H : Material s w κ η) (hu : AEStronglyMeasurable u (dom s)) :
    AEStronglyMeasurable (strain (dom s) w (projected u)) (dom s) := by
  have := H.rows.finite
  exact (H.weight.mul ((projected_meas hu).aemeasurable.pow_const 2).aestronglyMeasurable).integral_prod_right'

theorem density_meas (H : Material s w κ η) (hu : AEStronglyMeasurable u (dom s)) :
    AEStronglyMeasurable (density s w κ η u) (dom s) := by
  have := H.rows.finite
  have hd : AEStronglyMeasurable (fun z : V × V => dist z.1 z.2) ((dom s).prod (dom s)) :=
    (measurable_fst.dist measurable_snd).aestronglyMeasurable
  have hm : AEStronglyMeasurable (moment (dom s) w) (dom s) :=
    ((((hd.aemeasurable.pow_const 2).aestronglyMeasurable.mul
      H.weight).integral_prod_right').aemeasurable.div_const 3).aestronglyMeasurable
  have ht : AEStronglyMeasurable (trace s w u) (dom s) :=
    ((H.weight.mul ((projected_meas hu).mul hd)).integral_prod_right'.aemeasurable.div
      hm.aemeasurable).aestronglyMeasurable
  exact (H.ea.mul (strain_meas H hu)).add
    ((H.kb.sub ((H.ea.mul hm).aemeasurable.div_const 3).aestronglyMeasurable).mul
      (ht.aemeasurable.pow_const 2).aestronglyMeasurable)

/-- One pair of comparison factors for every displacement, including
finite-energy displacements before their L² regularity has been shown. -/
structure Sandwich (s : Set V) (w : V → V → ℝ) (κ η : V → ℝ) where
  L : ℝ
  U : ℝ
  pos : 0 < L
  up : 0 < U
  estimates : ∀ {u : V → V}, AEStronglyMeasurable u (dom s) → FiniteRows s w u →
    ∀ᵐ x ∂dom s, L * strain (dom s) w (projected u) x ≤ density s w κ η u x ∧
      density s w κ η u x ≤ U * strain (dom s) w (projected u) x

theorem factors (H : Material s w κ η) (hs : s.Nonempty) :
    Nonempty (Sandwich s w κ η) := by
  obtain ⟨c,hc,h⟩ := H.rows.lower
  obtain ⟨y,hy⟩ := hs
  have hp := hc.trans_le ((h y hy).trans (H.rows.upper hy))
  have hk := H.kp.trans_le ((H.bulk y hy).1.trans (H.bulk y hy).2)
  have ha := H.ap.trans_le ((H.shear y hy).1.trans (H.shear y hy).2)
  let L := min H.a₀ (3 * H.k₀ / upper s H.M)
  have hl : 0 < L := lt_min H.ap (div_pos (mul_pos (by norm_num) H.kp) hp)
  refine ⟨⟨L,H.a₁ + H.k₁ * (3/c),hl,by positivity,?_⟩⟩
  intro u hu hr
  filter_upwards [ae_restrict_mem (μ:=volume) H.rows.opened.measurableSet,hr] with x hx he
  rw [density_split]
  apply compare_row hc (h x hx) hl.le
    ⟨(min_le_left _ _).trans (H.shear x hx).1,(H.shear x hx).2⟩
    (H.bulk x hx).2 hk.le _ (trace_control H hu hx he)
  refine (mul_le_mul_of_nonneg_left (H.rows.upper hx) hl.le).trans ?_
  exact ((le_div_iff₀ hp).mp (min_le_right _ _)).trans
    (mul_le_mul_of_nonneg_left (H.bulk x hx).1 (by norm_num))

theorem lower_energy (H : Material s w κ η) (F : Sandwich s w κ η)
    (h : EnergyClass s w κ η u) :
    Integrable (strain (dom s) w (projected u)) (dom s) ∧
      F.L * longitudinal s w u ≤ energy s w κ η u := by
  have he := F.estimates h.meas h.rows
  have hi : Integrable (strain (dom s) w (projected u)) (dom s) := by
    refine (h.finite.div_const F.L).mono_nonneg (strain_meas H h.meas)
      (ae_of_all _ (strain_nonneg H u)) ?_
    filter_upwards [he] with x hx
    exact (le_div_iff₀' F.pos).mpr hx.1
  refine ⟨hi,?_⟩
  unfold longitudinal energy
  rw [← integral_const_mul]
  exact integral_mono_ae (hi.const_mul _) h.finite (he.mono fun _ h' => h'.1)

#print axioms strain_meas
#print axioms density_meas
#print axioms factors
#print axioms lower_energy

end

end NonLocalLib.Application.P4.Body
