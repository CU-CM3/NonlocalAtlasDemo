module

public import NonLocalLib.Kernel.BondBoundary
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Detecting L² separation by finitely many local averages

A point needs just one sufficiently large observation cell nearby.
The proof never sums over a cover, so overlapping balls incur no
multiplicity factor. The number of sampled cell integrals may depend
on the requested resolution.
-/

@[expose] public section

noncomputable section

open MeasureTheory Module Metric Set Filter
open scoped Classical

namespace NonLocalLib.Kernel.BondScale

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {S K A : Set E} {u v : E → ℝ} {R κ L : ℝ}

/-- K contains the nonzero values. S restricts both endpoints of bonds.
The intersection with a half-radius ball supplies the cell at a center. -/
structure Regular (S K : Set E) (κ : ℝ) : Prop where
  region : MeasurableSet S
  measurable : MeasurableSet K
  bounded : Bornology.IsBounded K
  inside : K ⊆ S
  pos : 0 < κ
  thick : ∀ x ∈ K, ∀ R ∈ Ioc (0 : ℝ) 1,
    κ * R ^ finrank ℝ E ≤ volume.real (S ∩ ball x (R / 2))

theorem regular_space (s : MeasurableSet K) (bounded : Bornology.IsBounded K) :
    Regular univ K (volume.real (ball (0 : E) 1) / 2 ^ finrank ℝ E) := by
  refine ⟨MeasurableSet.univ, s, bounded, subset_univ _, div_pos (ball_pos _ zero_lt_one)
    (by positivity), fun x _ R hr => ?_⟩
  rw [univ_inter, Measure.real, Measure.real, Measure.addHaar_ball_of_pos volume x (half_pos hr.1),
    ENNReal.toReal_mul, ENNReal.toReal_ofReal (by have := hr.1; positivity)]
  rw [div_pow]
  exact le_of_eq (by ring)

local notation "J" => Ioo (0 : ℝ) 1

theorem regular_interval : Regular J J (1 / 2) := by
  refine ⟨measurableSet_Ioo, measurableSet_Ioo, isBounded_Ioo _ _, subset_refl _,
    by norm_num, ?_⟩
  intro x hx R hr
  have finite : volume (J ∩ ball x (R / 2)) ≠ ⊤ :=
    (measure_mono inter_subset_left).trans_lt measure_Ioo_lt_top |>.ne
  rw [Module.finrank_self, pow_one]
  rcases le_or_gt x (1 / 2) with left | right
  · have sub : Ioo x (x + R / 2) ⊆ J ∩ ball x (R / 2) := by
      intro y hy
      rw [mem_inter_iff, mem_ball, Real.dist_eq, abs_lt]
      exact ⟨⟨hx.1.trans hy.1, by linarith only [hy.2, left, hr.2]⟩,
        by linarith only [hy.1, hr.1], by linarith only [hy.2]⟩
    apply le_trans _ (measureReal_mono sub finite)
    rw [Real.volume_real_Ioo_of_le (by linarith only [hr.1] : x ≤ x + R / 2)]
    linarith
  · have sub : Ioo (x - R / 2) x ⊆ J ∩ ball x (R / 2) := by
      intro y hy
      rw [mem_inter_iff, mem_ball, Real.dist_eq, abs_lt]
      exact ⟨⟨by linarith only [hy.1, right, hr.2], hy.2.trans hx.2⟩,
        by linarith only [hy.1], by linarith only [hy.2, hr.1]⟩
    apply le_trans _ (measureReal_mono sub finite)
    rw [Real.volume_real_Ioo_of_le (by linarith only [hr.1] : x - R / 2 ≤ x)]
    linarith

private theorem small_average (hu : Square u) (finite : volume A ≠ ⊤)
    (size : L ≤ volume.real A) (large : 0 ≤ L) (x : E)
    (sample : |∫ y in A, u y| ≤ R * L) :
    L * u x ^ 2 ≤ 2 * (∫ y in A, (u y - u x) ^ 2) + 4 * L * R ^ 2 := by
  have h₁ : IntegrableOn (fun y => u y ^ 2) A := hu.finite.integrableOn
  have h₂ : IntegrableOn (fun y => 2 * u x * u y) A := (hu.on_finite finite).const_mul _
  have h₃ : IntegrableOn (fun _ : E => u x ^ 2) A := integrableOn_const finite
  have h₄ : IntegrableOn (fun y => u y ^ 2 - 2 * u x * u y) A := h₁.sub h₂
  have expand (y : E) : (u y - u x) ^ 2 = u y ^ 2 - 2 * u x * u y + u x ^ 2 := by ring
  have bound : u x * (∫ y in A, u y) ≤ |u x| * (R * L) :=
    (le_abs_self _).trans ((abs_mul _ _).trans_le
      (mul_le_mul_of_nonneg_left sample (abs_nonneg _)))
  have rem := mul_nonneg large (sq_nonneg (|u x| - 2 * R))
  rw [sub_sq, sq_abs] at rem
  have pos : 0 ≤ ∫ y in A, u y ^ 2 := integral_nonneg fun _ => sq_nonneg _
  simp_rw [expand]
  rw [integral_add h₄ h₃, integral_sub h₁ h₂, integral_const_mul, setIntegral_const, smul_eq_mul]
  linarith only [bound, pos, rem, mul_le_mul_of_nonneg_right size (sq_nonneg (u x))]

private theorem sample_point (hu : Square u) (hv : Square v) (s : MeasurableSet S)
    (meas : MeasurableSet A) (finite : volume A ≠ ⊤) (size : L ≤ volume.real A)
    (large : 0 ≤ L) {x : E} (hx : x ∈ S) (sub : A ⊆ S) (near : A ⊆ closedBall x R)
    (sample : |(∫ y in A, u y) - ∫ y in A, v y| ≤ R * L) :
    L * (u x - v x) ^ 2 ≤
      4 * (oscillation S u R x + oscillation S v R x) + 4 * L * R ^ 2 := by
  rw [← integral_sub (hu.on_finite finite) (hv.on_finite finite)] at sample
  have ht := small_average (hu.sub hv) finite size large x sample
  have iu := hu.sub_const finite (u x)
  have iv := hv.sub_const finite (v x)
  have mid : (∫ y in A, (u y - v y - (u x - v x)) ^ 2) ≤
      ∫ y in A, 2 * ((u y - u x) ^ 2 + (v y - v x) ^ 2) := by
    apply integral_mono ((hu.sub hv).sub_const finite (u x - v x)) ((iu.add iv).const_mul _)
    intro y
    change (u y - v y - (u x - v x)) ^ 2 ≤ 2 * ((u y - u x) ^ 2 + (v y - v x) ^ 2)
    linarith only [sq_nonneg (u y - u x + (v y - v x))]
  rw [integral_const_mul, integral_add iu iv] at mid
  linarith only [ht, mid, cell hu s meas hx sub near, cell hv s meas hx sub near]

/-- The finite list of test sets at a given radius. -/
def tests (S : Set E) (R : ℝ) (y : E) := S ∩ ball y (R / 2)

theorem tests_finite (S : Set E) (R : ℝ) (y : E) : volume (tests S R y) ≠ ⊤ :=
  ((measure_mono inter_subset_right).trans_lt measure_ball_lt_top).ne

theorem sample_global (reg : Regular S K κ) (hr : R ∈ Ioc (0 : ℝ) 1)
    {T : Set E} (centers : T ⊆ K) (cover : K ⊆ ⋃ y ∈ T, ball y (R / 2))
    (hu : Square u) (hv : Square v) (ou : ∀ x ∉ K, u x = 0) (ov : ∀ x ∉ K, v x = 0)
    (sample : ∀ y ∈ T, |(∫ z in tests S R y, u z) - ∫ z in tests S R y, v z| ≤
      R * (κ * R ^ finrank ℝ E)) :
    (κ * R ^ finrank ℝ E) * mass (fun x => u x - v x) ≤
      4 * (scatter S u R + scatter S v R) +
      volume.real K * (4 * (κ * R ^ finrank ℝ E) * R ^ 2) := by
  let B := κ * R ^ finrank ℝ E
  let D := K.indicator (fun _ => 4 * B * R ^ 2)
  have pos := mul_nonneg reg.pos.le (pow_nonneg hr.1.le (finrank ℝ E))
  have bd (x : E) : B * (u x - v x) ^ 2 ≤
      4 * (oscillation S u R x + oscillation S v R x) + D x := by
    by_cases hx : x ∈ K
    · obtain ⟨y, hy, hxy⟩ := mem_iUnion₂.mp (cover hx)
      have near : tests S R y ⊆ closedBall x R := by
        intro z hz
        exact mem_closedBall.mpr ((dist_triangle z y x).trans (by
          rw [dist_comm y x]
          linarith only [mem_ball.mp hxy, mem_ball.mp hz.2]))
      rw [show D x = 4 * B * R ^ 2 from indicator_of_mem hx _]
      exact sample_point hu hv reg.region (reg.region.inter measurableSet_ball)
        (tests_finite _ _ _) (reg.thick y (centers hy) R hr) pos (reg.inside hx)
        inter_subset_left near (sample y hy)
    · rw [ou x hx, ov x hx, show D x = 0 from indicator_of_notMem hx _]
      simp only [sub_zero, zero_pow (by decide : 2 ≠ 0), mul_zero, add_zero]
      exact mul_nonneg (by norm_num) (add_nonneg (oscillation_nonneg _ _ _ _)
        (oscillation_nonneg _ _ _ _))
  have left := (hu.sub hv).finite.const_mul B
  have first := oscillation_integrable hu reg.region R
  have second := oscillation_integrable hv reg.region R
  have both : Integrable (fun x => oscillation S u R x + oscillation S v R x) :=
    first.add second
  have last : Integrable D := (integrableOn_const
    (C := 4 * B * R ^ 2) reg.bounded.measure_lt_top.ne).integrable_indicator reg.measurable
  have result := integral_mono left (((both.const_mul 4).add last)) bd
  change (∫ x, B * (u x - v x) ^ 2) ≤
    ∫ x, 4 * (oscillation S u R x + oscillation S v R x) + D x at result
  rw [integral_const_mul, integral_add (both.const_mul 4) last, integral_const_mul,
    integral_add first second, ← scatter_eq hu reg.region, ← scatter_eq hv reg.region] at result
  unfold D at result
  rw [integral_indicator reg.measurable, setIntegral_const, smul_eq_mul] at result
  exact result

end NonLocalLib.Kernel.BondScale
