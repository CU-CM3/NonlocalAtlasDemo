module

public import NonLocalLib.Application.M7
public import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

public section

open MeasureTheory Filter Set NonLocalLib.Kernel.Obstacle
open scoped RealInnerProductSpace

/-!
# M7 · A zero gap at a time step

Use the ambient domain of Case 1 or 2. Ω is its interior region and
ν is the ambient measure. Case 2 uses Ω equal to the entire domain.
In Case 1 the interior-to-admissible extension property is the one in
§2.2, (2.12)–(2.15). Neither a pointwise multiplier nor an interior
obstacle inequality is assumed.
-/

namespace NonLocalLib.Application.M7.Sign

noncomputable section

variable {X : Type*} [MeasurableSpace X] {ν : Measure X} [IsFiniteMeasure ν]
    {K : X → X → ℝ} {Ω : Set X}

/-- The bounded row mass follows from (H1) on the enlarged domain. -/
structure Kernel (ν : Measure X) (K : X → X → ℝ) : Prop where
  meas : Measurable (Function.uncurry K)
  pos : ∀ x y, 0 ≤ K x y
  sym : ∀ x y, K x y = K y x
  mass : ∃ M : ℝ, ∀ᵐ x ∂ν, Integrable (K x) ν ∧ (∫ y, K x y ∂ν) ≤ M

def op (ν : Measure X) (K : X → X → ℝ) (u : X → ℝ) (x : X) : ℝ :=
  ∫ y, K x y * (u x - u y) ∂ν

def form (ν : Measure X) (K : X → X → ℝ) (u v : X → ℝ) : ℝ :=
  (∫ p : X × X, K p.1 p.2 * (u p.1 - u p.2) * (v p.1 - v p.2) ∂ν.prod ν) / 2

def Admissible (ν : Measure X) (Ω : Set X) (K : X → X → ℝ) (v : X → ℝ) : Prop :=
  Measurable v ∧ MemLp v 2 ν ∧
    (∀ᵐ x ∂ν.restrict Ωᶜ, op ν K v x = 0) ∧
    (∀ᵐ x ∂ν.restrict Ω, v x ∈ Icc (-1 : ℝ) 1)

private theorem weighted (h : Kernel ν K) {u : X → ℝ} (hu : Measurable u) (iu : MemLp u 2 ν) :
    Integrable (fun p : X × X => K p.1 p.2 * u p.1 ^ 2) (ν.prod ν) := by
  obtain ⟨M, hM⟩ := h.mass
  let F (p : X × X) := K p.1 p.2 * u p.1 ^ 2
  have meas : Measurable F := h.meas.mul ((hu.comp measurable_fst).pow_const (2 : ℕ))
  apply (integrable_prod_iff meas.aestronglyMeasurable).mpr
  refine ⟨hM.mono fun x hx => hx.1.mul_const (u x ^ 2), ?_⟩
  have eq (x y : X) : ‖F (x,y)‖ = F (x,y) :=
    Real.norm_of_nonneg (mul_nonneg (h.pos _ _) (sq_nonneg _))
  simp_rw [eq]
  apply (iu.integrable_sq.const_mul M).mono'
    meas.stronglyMeasurable.integral_prod_right'.aestronglyMeasurable
  filter_upwards [hM] with x hx
  rw [Real.norm_of_nonneg (integral_nonneg fun y => mul_nonneg (h.pos x y) (sq_nonneg _))]
  change (∫ y, K x y * u x ^ 2 ∂ν) ≤ M * u x ^ 2
  rw [integral_mul_const]
  exact mul_le_mul_of_nonneg_right hx.2 (sq_nonneg _)

private theorem paired (h : Kernel ν K) {u v : X → ℝ} (hu : Measurable u) (iu : MemLp u 2 ν)
    (hv : Measurable v) (iv : MemLp v 2 ν) :
    Integrable (fun p : X × X => K p.1 p.2 * (u p.1 - u p.2) * v p.1) (ν.prod ν) := by
  have a := weighted h hu iu
  have b := weighted h hv iv
  have meas : Measurable (fun p : X × X => K p.1 p.2 * (u p.1 - u p.2) * v p.1) :=
    (h.meas.mul ((hu.comp measurable_fst).sub (hu.comp measurable_snd))).mul
      (hv.comp measurable_fst)
  apply ((a.add a.swap).add b).mono' meas.aestronglyMeasurable
  refine .of_forall fun p => ?_
  change ‖K p.1 p.2 * (u p.1 - u p.2) * v p.1‖ ≤
    K p.1 p.2 * u p.1 ^ 2 + K p.2 p.1 * u p.2 ^ 2 + K p.1 p.2 * v p.1 ^ 2
  rw [h.sym p.2 p.1, Real.norm_eq_abs, mul_assoc, abs_mul, abs_of_nonneg (h.pos _ _),
    ← mul_add, ← mul_add]
  apply mul_le_mul_of_nonneg_left _ (h.pos _ _)
  rw [abs_le]
  constructor
  · nlinarith only [sq_nonneg (u p.1 + v p.1), sq_nonneg (u p.2 - v p.1),
      sq_nonneg (u p.1), sq_nonneg (u p.2)]
  · nlinarith only [sq_nonneg (u p.1 - v p.1), sq_nonneg (u p.2 + v p.1),
      sq_nonneg (u p.1), sq_nonneg (u p.2)]

private theorem pairing (h : Kernel ν K) (hΩ : MeasurableSet Ω) {u v : X → ℝ}
    (hu : Measurable u) (iu : MemLp u 2 ν) (hv : Measurable v) (iv : MemLp v 2 ν)
    (ext : ∀ᵐ x ∂ν.restrict Ωᶜ, op ν K u x = 0) :
    Integrable (fun x => op ν K u x * v x) (ν.restrict Ω) ∧
    form ν K u v = ∫ x in Ω, op ν K u x * v x ∂ν := by
  let F (p : X × X) := K p.1 p.2 * (u p.1 - u p.2) * v p.1
  have hi : Integrable F (ν.prod ν) := paired h hu iu hv iv
  have prod (x : X) : (∫ y, F (x,y) ∂ν) = op ν K u x * v x :=
    integral_mul_const (v x) (fun y => K x y * (u x - u y))
  have int : Integrable (fun x => op ν K u x * v x) ν := by
    simpa only [prod] using hi.integral_prod_left
  have outside : (∫ x in Ωᶜ, op ν K u x * v x ∂ν) = 0 := by
    rw [← integral_zero (α := X) (μ := ν.restrict Ωᶜ) (G := ℝ)]
    apply integral_congr_ae
    filter_upwards [ext] with x hx
    rw [hx, zero_mul]
  have idF : (fun p : X × X => K p.1 p.2 * (u p.1 - u p.2) * (v p.1 - v p.2)) =
      fun p => F p + F p.swap := by
    funext p
    simp only [F, Prod.fst_swap, Prod.snd_swap, h.sym p.2 p.1]
    ring
  refine ⟨int.integrableOn, ?_⟩
  unfold form
  have sw : Integrable (fun p => F (Prod.swap p)) (ν.prod ν) := hi.swap
  rw [idF, integral_add hi sw, integral_prod_swap F, integral_prod F hi]
  simp_rw [prod]
  rw [← integral_add_compl hΩ int, outside]
  ring

/-- The driving field on Ω in equation (3.13). -/
def driving (ν : Measure X) (K : X → X → ℝ) (u w : X → ℝ) (x : X) : ℝ :=
  w x + ∫ y, K x y * u y ∂ν

-- claim: M7-result-4@1
/-- Theorem 3.8, p. 16. Start with the second line of (Pᵏ), p. 11,
in its double-integral form. Use the extension property of §2.2, the
zero exterior flux and the zero gap to derive all three sign cases.
The interval at zero is the pointwise rule, subject still to mass and
the other equation of (Pᵏ). -/
theorem zeroGap (h : Kernel ν K) (hΩ : MeasurableSet Ω) {c : ℝ}
    (gap : ∀ᵐ x ∂ν.restrict Ω, (∫ y, K x y ∂ν) = c)
    (extend : ∀ v : X → ℝ, Measurable v → MemLp v 2 (ν.restrict Ω) →
      ∃ z : X → ℝ, Measurable z ∧ MemLp z 2 ν ∧
        (∀ᵐ x ∂ν.restrict Ωᶜ, op ν K z x = 0) ∧ z =ᵐ[ν.restrict Ω] v)
    {u w : X → ℝ} (hu : Admissible ν Ω K u)
    (hw : Measurable w) (iw : MemLp w 2 (ν.restrict Ω))
    (pk : ∀ z, Admissible ν Ω K z →
      0 ≤ form ν K u (z - u) + ∫ x in Ω, (-c * u x - w x) * (z x - u x) ∂ν) :
    (∀ᵐ x ∂ν.restrict Ω, (0 < driving ν K u w x → u x = 1) ∧
      (driving ν K u w x < 0 → u x = -1) ∧
      (driving ν K u w x = 0 → u x ∈ Icc (-1 : ℝ) 1)) ∧
    (∀ r : ℝ, Selects 0 r ↔ r ∈ Icc (-1 : ℝ) 1) ∧
    ((ν.restrict Ω) {x | driving ν K u w x = 0} = 0 →
      ∀ᵐ x ∂ν.restrict Ω, u x = 1 ∨ u x = -1) := by
  obtain ⟨mu, iu, exterior, box⟩ := hu
  have iuΩ : MemLp u 2 (ν.restrict Ω) := iu.mono_measure Measure.restrict_le_self
  have flux : Integrable (fun p : X × X => K p.1 p.2 * (u p.1 - u p.2)) (ν.prod ν) := by
    simpa only [mul_one] using paired h mu iu measurable_const (memLp_const (1 : ℝ))
  have identity : ∀ᵐ x ∂ν.restrict Ω,
      driving ν K u w x = w x + c * u x - op ν K u x := by
    obtain ⟨_, mass⟩ := h.mass
    filter_upwards [gap, ae_restrict_of_ae mass, ae_restrict_of_ae flux.prod_right_ae]
      with x hx hm hf
    have i : Integrable (fun y => K x y * u x) ν := hm.1.mul_const _
    have j : Integrable (fun y => K x y * u y) ν := by
      convert i.sub hf using 1
      funext y
      simp only [Pi.sub_apply]
      ring
    unfold driving op
    simp_rw [mul_sub]
    rw [integral_sub i j, integral_mul_const, hx]
    ring
  have mg : Measurable (driving ν K u w) :=
    hw.add ((h.meas.mul (mu.comp measurable_snd)).stronglyMeasurable.integral_prod_right').measurable
  have ig : Integrable (driving ν K u w) (ν.restrict Ω) := by
    have i := (iw.integrable (by norm_num)).add ((iuΩ.integrable (by norm_num)).const_mul c)
    exact (i.sub flux.integral_prod_left.integrableOn).congr (identity.mono fun _ hx => hx.symm)
  have vi : Weak (ν.restrict Ω) (driving ν K u w) u := by
    intro v mv bv
    have iv : MemLp v 2 (ν.restrict Ω) := by
      apply MemLp.of_bound mv.aestronglyMeasurable 1
      filter_upwards [bv] with x hx
      exact (Real.norm_eq_abs _).trans_le (abs_le.mpr hx)
    obtain ⟨z, mz, iz, ez, zv⟩ := extend v mv iv
    have bz : ∀ᵐ x ∂ν.restrict Ω, z x ∈ Icc (-1 : ℝ) 1 := by
      filter_upwards [zv, bv] with x hx bx
      rwa [hx]
    have inequality := pk z ⟨mz, iz, ez, bz⟩
    obtain ⟨i, eq⟩ := pairing h hΩ mu iu (mz.sub mu) (iz.sub iu) exterior
    have j : Integrable (fun x => (-c * u x - w x) * (z x - u x)) (ν.restrict Ω) :=
      ((iuΩ.const_mul (-c)).sub iw).integrable_mul
        ((iz.sub iu).mono_measure Measure.restrict_le_self)
    rw [eq, ← integral_add i j] at inequality
    apply neg_nonneg.mp
    rw [← integral_neg]
    refine inequality.trans_eq (integral_congr_ae ?_)
    filter_upwards [identity, zv] with x hx hz
    simp only [Pi.sub_apply, hz, hx]
    ring
  obtain ⟨cases, zero⟩ := discreteSign mg ig mu box vi
  refine ⟨cases, zero, fun nozero => ?_⟩
  have nz : ∀ᵐ x ∂ν.restrict Ω, driving ν K u w x ≠ 0 := by
    simpa only [ae_iff, not_not] using nozero
  filter_upwards [cases, nz] with x hx hn
  exact hn.lt_or_gt.elim (fun lt => Or.inr (hx.2.1 lt)) (fun gt => Or.inl (hx.1 gt))

#print axioms zeroGap

end

end NonLocalLib.Application.M7.Sign
