module

public import NonLocalLib.Kernel.Extinction
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# E6 · Positivity on compact sets and local continuity

De Pablo, Quirós, Rodríguez and Vázquez, arXiv:1104.0306v1, p. 30.
-/

public section
namespace NonLocalLib.Application.E6Regularity
open MeasureTheory Set Real Filter Topology

-- claim: E6-t9-1@2
/-- For the nonzero branch, a local lower bound for u^m from the
reflected extension gives a uniform positive lower bound for u on a
compact set, even without knowing continuity of u. Each patch supplies
its own measure, profile and constant. The nonzero extension and local
half-Harnack estimate on those patches remain hypotheses. -/
theorem compact_bound {X Y : Type*} [TopologicalSpace X] [MeasurableSpace Y]
    {K : Set X} (hc : IsCompact K) {u : X → ℝ} (hu : ∀ y, 0 ≤ u y)
    {m : ℝ} (hm : 0 < m)
    (patch : ∀ x ∈ K, ∃ S ∈ 𝓝[K] x, ∃ (μ : Measure Y) (w : Y → ℝ) (C : ℝ),
      0 < C ∧ Integrable (fun y => |w y| ^ (2:ℝ)) μ ∧ ¬ w =ᵐ[μ] 0 ∧
      ∀ z ∈ S, C * Real.sqrt (∫ y, |w y| ^ (2:ℝ) ∂μ) ≤ u z ^ m) :
    ∃ c > (0:ℝ), ∀ x ∈ K, c ≤ u x := by
  refine hc.induction_on (p := fun S => ∃ c > (0:ℝ), ∀ x ∈ S, c ≤ u x)
    ⟨1, zero_lt_one, by simp⟩ ?_ ?_ ?_
  · rintro s t h ⟨c, hc', b⟩
    exact ⟨c, hc', fun x hx => b x (h hx)⟩
  · rintro s t ⟨a, ha, hsa⟩ ⟨b, hb, htb⟩
    refine ⟨min a b, lt_min ha hb, ?_⟩
    rintro x (hx|hx)
    · exact (min_le_left _ _).trans (hsa x hx)
    · exact (min_le_right _ _).trans (htb x hx)
  · intro x hx
    obtain ⟨S, hs, μ, w, C, hC, iw, nw, h⟩ := patch x hx
    have hi : 0 < ∫ y, |w y| ^ (2:ℝ) ∂μ := by
      refine lt_of_le_of_ne (integral_nonneg fun _ => rpow_nonneg (abs_nonneg _) _) ?_
      exact fun hz => nw (NonLocalLib.Kernel.Extinction.zero_of_moment iw hz.symm)
    have hp := mul_pos hC (sqrt_pos.mpr hi)
    refine ⟨S, hs, _, rpow_pos_of_pos hp m⁻¹, fun y hy => ?_⟩
    simpa only [rpow_rpow_inv (hu y) hm.ne'] using
      rpow_le_rpow hp.le (h y hy) (inv_pos.mpr hm).le

#print axioms compact_bound

theorem power_slope {r a b : ℝ} (hr : 0 < r) (ha : 0 < a)
    {x y : ℝ} (hx : x ∈ Icc a b) (hy : y ∈ Icc a b) (hxy : x ≤ y) :
    y ^ r - x ^ r ≤ r * max (a ^ (r-1)) (b ^ (r-1)) * (y-x) := by
  rcases hxy.eq_or_lt with h|h
  · simp [h]
  have hd : ∀ z ∈ Ioo x y, HasDerivAt (fun t : ℝ => t ^ r) (r * z ^ (r-1)) z :=
    fun z hz => hasDerivAt_rpow_const (Or.inl (ha.trans (hx.1.trans_lt hz.1)).ne')
  obtain ⟨z, hz, d⟩ := exists_hasDerivAt_eq_slope (fun t : ℝ => t ^ r)
    (fun t => r * t ^ (r-1)) h (continuous_rpow_const hr.le).continuousOn hd
  have h₁ := hx.1.trans hz.1.le
  have h₂ := hz.2.le.trans hy.2
  have bound : z ^ (r-1) ≤ max (a ^ (r-1)) (b ^ (r-1)) := by
    rcases le_total r 1 with h'|h'
    · exact (rpow_le_rpow_of_nonpos ha h₁ (sub_nonpos.mpr h')).trans (le_max_left _ _)
    · exact (rpow_le_rpow (ha.le.trans h₁) h₂ (sub_nonneg.mpr h')).trans (le_max_right _ _)
  rw [← div_le_iff₀ (sub_pos.mpr h), ← d]
  exact mul_le_mul_of_nonneg_left bound hr.le

-- claim: E6-t9-2@1
/-- Transfer a Hölder estimate on v = u^m to the inverse power on
a fixed positive cylinder. Explicit Lipschitz control works on both
sides of m = 1. The Hölder estimate on v and positive lower and finite
upper bounds are inputs. No global seminorm down to time zero is claimed. -/
theorem holder_inverse {X : Type*} [MetricSpace X] {K : Set X} {v : X → ℝ}
    {a b C α m : ℝ} (hm : 0 < m) (ha : 0 < a)
    (hb : ∀ x ∈ K, v x ∈ Icc a b)
    (h : ∀ x ∈ K, ∀ y ∈ K, |v x - v y| ≤ C * dist x y ^ α) :
    ∃ D : ℝ, ∀ x ∈ K, ∀ y ∈ K,
      |v x ^ m⁻¹ - v y ^ m⁻¹| ≤ D * dist x y ^ α := by
  let r := m⁻¹
  have hr := inv_pos.mpr hm
  let L := r * max (a ^ (r-1)) (b ^ (r-1))
  have hl : 0 ≤ L := mul_nonneg hr.le
    ((rpow_nonneg ha.le _).trans (le_max_left _ _))
  have one (x : X) (hx : x ∈ K) (y : X) (hy : y ∈ K) (hxy : v y ≤ v x) :
      |v x ^ r - v y ^ r| ≤ L * C * dist x y ^ α := by
    rw [abs_of_nonneg (sub_nonneg.mpr
      (rpow_le_rpow (ha.le.trans (hb y hy).1) hxy hr.le)), mul_assoc]
    exact (power_slope hr ha (hb y hy) (hb x hx) hxy).trans
      (mul_le_mul_of_nonneg_left ((le_abs_self _).trans (h x hx y hy)) hl)
  refine ⟨L*C, fun x hx y hy => ?_⟩
  rcases le_total (v y) (v x) with hxy|hxy
  · exact one x hx y hy hxy
  rw [abs_sub_comm, dist_comm]
  exact one y hy x hx hxy

#print axioms holder_inverse

end NonLocalLib.Application.E6Regularity
