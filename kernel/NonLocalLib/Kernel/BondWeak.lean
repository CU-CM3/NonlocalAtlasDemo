module

public import NonLocalLib.Kernel.BondQuotient
public import NonLocalLib.Kernel.Regional
public import NonLocalLib.Kernel.WeakMinimum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Distributional limits of the interior difference quotients

Compact tests eventually avoid the excluded collar. A change of variables
moves the discrete derivative onto the test. Its Taylor error vanishes by
the common L² bound. A weak dual cluster point then represents all the
test limits by one element of L², without selecting a countable test set.
-/

@[expose] public section

noncomputable section

open MeasureTheory Module Metric Set Filter Topology
open scoped ContDiff Classical RealInnerProductSpace

namespace NonLocalLib.Kernel.BondScale

/-- A bounded Hilbert sequence has a single representative for every
convergent scalar test, including an uncountable family of such tests. -/
theorem realize {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] {g : ℕ → H} {B : ℝ} (bounded : ∀ n, ‖g n‖ ≤ B) :
    ∃ y : H, ‖y‖ ≤ B ∧ ∀ v : H, ∀ r : ℝ,
      Tendsto (fun n => ⟪g n, v⟫) atTop (𝓝 r) → ⟪y, v⟫ = r := by
  let W (n : ℕ) : WeakDual ℝ H := StrongDual.toWeakDual (InnerProductSpace.toDual ℝ H (g n))
  have compact := WeakDual.isCompact_closedBall (0 : StrongDual ℝ H) B
  have inside : ∀ᶠ n in atTop, W n ∈
      WeakDual.toStrongDual ⁻¹' closedBall (0 : StrongDual ℝ H) B := by
    filter_upwards with n
    rw [mem_preimage, mem_closedBall, dist_zero_right]
    change ‖InnerProductSpace.toDual ℝ H (g n)‖ ≤ B
    rw [(InnerProductSpace.toDual ℝ H).norm_map]
    exact bounded n
  obtain ⟨w, hw, cluster⟩ := compact.exists_mapClusterPt_of_frequently inside.frequently
  refine ⟨WeakMinimum.point w, ?_, ?_⟩
  · rw [mem_preimage, mem_closedBall, dist_zero_right] at hw
    rw [WeakMinimum.point, (InnerProductSpace.toDual ℝ H).symm.norm_map]
    exact hw
  · intro v r lim
    let l := 𝓝 w ⊓ Filter.map W atTop
    have : l.NeBot := cluster
    have a : Tendsto (fun f : WeakDual ℝ H => f v) l (𝓝 (w v)) :=
      ((WeakDual.continuous_eval continuous_id v).tendsto w).mono_left inf_le_left
    have b : Tendsto (fun f : WeakDual ℝ H => f v) l (𝓝 r) :=
      (tendsto_map'_iff.mpr lim).mono_left inf_le_right
    rw [WeakMinimum.point, InnerProductSpace.toDual_symm_apply]
    exact tendsto_nhds_unique a b

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {K S : Set E} {u v φ : E → ℝ} {h σ M : ℝ} {e : E}

theorem Square.norm_sq (hu : Square u) : ‖hu.asLp‖ ^ 2 = mass u := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def, mass]
  apply integral_congr_ae
  filter_upwards [hu.coe_asLp] with x hx
  rw [real_inner_self_eq_norm_sq, hx, Real.norm_eq_abs, sq_abs]

theorem Square.product (hu : Square u) (hv : Square v) :
    Integrable (fun x => u x * v x) := hu.memLp.integrable_mul hv.memLp

theorem Square.test (hu : Square u) (hv : Square v) :
    ⟪hu.asLp, hv.asLp⟫ = ∫ x, u x * v x := by
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [hu.coe_asLp, hv.coe_asLp] with x hx hy
  rw [hx, hy, Real.inner_apply, mul_comm]

theorem square_of_compact (hv : Continuous v) (cv : HasCompactSupport v) : Square v :=
  ⟨hv.measurable, (memLp_two_iff_integrable_sq hv.aestronglyMeasurable).mp
    (hv.memLp_of_hasCompactSupport cv)⟩

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private theorem test_error (b : Horizon.Bounds φ M) (he : ‖e‖ ≤ 1)
    (hh : 0 < h) (small : h ≤ 1) (x : E) :
    |(φ (x - h • e) - φ x) / h + fderiv ℝ φ x e| ≤ M * h := by
  have len : ‖-(h • e)‖ ≤ h := by
    rw [norm_neg, norm_smul_of_nonneg hh.le]
    exact mul_le_of_le_one_right hh.le he
  have t := Directional.remainder b.smooth b.third x (-(h • e))
  rw [← sub_eq_add_neg, map_neg, map_smul, smul_eq_mul] at t
  have q := (Directional.quad_bound φ x (-(h • e))).trans
    (mul_le_mul (b.second x) (pow_le_pow_left₀ (norm_nonneg _) len 2)
      (sq_nonneg _) b.nonneg)
  have r := t.trans (mul_le_mul_of_nonneg_left
    ((pow_le_pow_left₀ (norm_nonneg _) len 3).trans
      (show h ^ 3 ≤ h ^ 2 by rw [pow_succ]; exact mul_le_of_le_one_right (sq_nonneg _) small))
    (div_nonneg b.nonneg zero_le_two))
  rw [div_add' _ _ _ hh.ne', abs_div, abs_of_pos hh, div_le_iff₀ hh]
  rcases abs_le.mp q with ⟨q₁, q₂⟩
  rcases abs_le.mp r with ⟨r₁, r₂⟩
  exact abs_le.mpr ⟨by linarith only [q₁, r₁], by linarith only [q₂, r₂]⟩

private theorem integration_by_parts (hu : Square u) (test : Square φ)
    (m : Regional.Margin S φ σ) (small : 2 * h ≤ σ) (e : E) :
    (∫ x, quotient S u h e x * φ x) =
      ∫ x, u x * ((φ (x - h • e) - φ x) / h) := by
  have first (x : E) : quotient S u h e x * φ x =
      (u (x + h • e) * φ x - u x * φ x) / h := by
    by_cases z : φ x = 0
    · simp [z]
    have hx : x ∈ deep S h := by
      apply mem_iInter.mpr
      intro y
      exact small.trans (le_of_not_gt fun near => y.property (m.inside x z y.val near))
    rw [quotient, jump, indicator_of_mem hx]
    ring
  have second (x : E) : u x * ((φ (x - h • e) - φ x) / h) =
      (u x * φ (x - h • e) - u x * φ x) / h := by ring
  have shifted : Square (fun x => φ (x - h • e)) :=
    ⟨test.measurable.comp (measurable_id.sub_const _), test.finite.comp_sub_right _⟩
  have moved : Square (fun x => u (x + h • e)) :=
    ⟨hu.measurable.comp (measurable_id.add_const _), hu.finite.comp_add_right _⟩
  have eq : (∫ x, u (x + h • e) * φ x) = ∫ y, u y * φ (y - h • e) := by
    rw [← integral_add_right_eq_self (fun y => u y * φ (y - h • e)) (h • e)]
    simp only [add_sub_cancel_right]
  simp_rw [first, second]
  rw [integral_div, integral_div, integral_sub (moved.product test)
    (hu.product test), eq,
    integral_sub (hu.product shifted) (hu.product test)]

theorem abs_test_error (hu : Square u) (finite : volume K ≠ ⊤)
    (out : ∀ x ∉ K, u x = 0) (b : Horizon.Bounds φ M)
    (m : Regional.Margin S φ σ) (he : ‖e‖ ≤ 1) (hh : 0 < h)
    (small : h ≤ 1) (fits : 2 * h ≤ σ)
    (test : Square φ) (der : Square (fun x => fderiv ℝ φ x e)) :
    |(∫ x, quotient S u h e x * φ x) + ∫ x, u x * fderiv ℝ φ x e| ≤
      (volume.real K + mass u) * (M * h) := by
  have shifted : Square (fun x => φ (x - h • e)) :=
    ⟨test.measurable.comp (measurable_id.sub_const _), test.finite.comp_sub_right _⟩
  have back : Integrable (fun x => u x * ((φ (x - h • e) - φ x) / h)) := by
    simp_rw [← mul_div_assoc]
    exact (hu.memLp.integrable_mul (shifted.sub test).memLp).div_const _
  have one : IntegrableOn (fun _ : E => (1 : ℝ)) K := integrableOn_const finite
  have absint : IntegrableOn (fun x => 1 + u x ^ 2) K := one.add hu.finite.integrableOn
  have pos : 0 ≤ᵐ[volume] fun x => u x ^ 2 := Eventually.of_forall fun _ => sq_nonneg _
  rw [integration_by_parts hu test m fits, ← integral_add back (hu.product der)]
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := K)
    (fun x hx => by simp [out x hx]), ← Real.norm_eq_abs]
  apply le_trans (norm_integral_le_of_norm_le (absint.mul_const (M * h)) ?_)
  · rw [integral_mul_const, integral_add one hu.finite.integrableOn,
      setIntegral_const, smul_eq_mul, mul_one]
    exact mul_le_mul_of_nonneg_right
      (add_le_add_right (setIntegral_le_integral hu.finite pos) _) (mul_nonneg b.nonneg hh.le)
  · filter_upwards with x
    rw [Real.norm_eq_abs, ← mul_add, abs_mul]
    apply mul_le_mul _ (test_error b he hh small x) (abs_nonneg _) (by positivity)
    exact abs_le.mpr ⟨by linarith only [sq_nonneg (u x + 1 / 2)],
      by linarith only [sq_nonneg (u x - 1 / 2)]⟩

end NonLocalLib.Kernel.BondScale
