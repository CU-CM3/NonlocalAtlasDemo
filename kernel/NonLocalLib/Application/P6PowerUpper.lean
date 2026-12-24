module

public import NonLocalLib.Application.P6Coercivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FunProp

/-!
# P6 · Upper estimate at a fixed horizon

Du and Tian, arXiv:1710.05119v1 (2017), §5, Theorem 4, p. 12.
The far tail uses only monotonicity. The near integral is rescaled
entirely within the interval of the exact power law.
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.P6.Scaling
open MeasureTheory Set NonLocalLib.Kernel.Periodic
open scoped Real

variable {δ ε c α a r : ℝ} {ρ : ℝ → ℝ}

lemma Singular.upper_at (H : Singular ρ ε c α) (hd : 0 < δ) (ha : 0 < a)
    (hr : 0 < r) (hrd : r < δ) :
    sineMoment δ (fun t => scaled ρ δ t / t) a ≤
      2 * (a * (∫ t in (0:ℝ)..r, scaled ρ δ t) + (scaled ρ δ r / r) * (a⁻¹ * 2)) := by
  let f := fun t => Real.sin (a*t)
  let q := ratio ρ δ
  have hf : Continuous f := by unfold f; fun_prop
  have eq : (fun t => q t * f t) =ᵐ[volume.restrict (Ioc 0 δ)]
      fun t => scaled ρ δ t / t * Real.sin (a*t) := by
    filter_upwards [ratio_ae ρ δ] with t ht
    exact congrArg (fun y => y * Real.sin (a*t)) ht
  have hi := ((H.halfMass hd).integrable_ratio a).congr_fun_ae eq.symm
  have h₀ := hi.mono_set (Ioc_subset_Ioc le_rfl hrd.le)
  have h₁ := hi.mono_set (Ioc_subset_Ioc hr.le le_rfl)
  have hr' : q r = scaled ρ δ r / r := ite_eq_left hrd
  have head : (∫ t in (0:ℝ)..r, q t * f t) ≤ a * (∫ t in (0:ℝ)..r, scaled ρ δ t) := by
    rw [intervalIntegral.integral_of_le hr.le,intervalIntegral.integral_of_le hr.le,
      ← integral_const_mul]
    apply setIntegral_mono_on h₀
      (((H.halfMass hd).finite.mono_set (Ioc_subset_Ioc le_rfl hrd.le)).const_mul a)
      measurableSet_Ioc
    intro t ht
    have ht₀ := ht.1
    have hq := (H.halfMass hd).nonneg t ⟨ht.1,ht.2.trans hrd.le⟩
    rw [show q t = scaled ρ δ t / t from ite_eq_left (ht.2.trans_lt hrd)]
    exact (mul_le_mul_of_nonneg_left (Real.sin_le (mul_pos ha ht₀).le)
      (div_nonneg hq ht₀.le)).trans_eq (by field_simp)
  obtain ⟨ξ,_,he⟩ := exists_eq_const_mul_intervalIntegral_of_nonneg_of_antitoneOn
    hrd.le (show 0 ≤ q δ by simp [q,ratio])
    ((H.antitone hd).mono (show Icc r δ ⊆ Ioc (0:ℝ) δ from
      fun _ h => ⟨hr.trans_le h.1,h.2⟩)) (hf.intervalIntegrable _ _)
  have tail : (∫ t in r..δ, q t * f t) ≤ scaled ρ δ r / r * (a⁻¹ * 2) := by
    rw [he,hr']
    apply mul_le_mul_of_nonneg_left _
      (div_nonneg ((H.halfMass hd).nonneg r ⟨hr,hrd.le⟩) hr.le)
    unfold f
    rw [intervalIntegral.integral_comp_mul_left Real.sin ha.ne',integral_sin,smul_eq_mul]
    apply mul_le_mul_of_nonneg_left _ (inv_nonneg.mpr ha.le)
    linarith [Real.cos_le_one (a*r),Real.neg_one_le_cos (a*ξ)]
  rw [sineMoment,← integral_congr_ae eq,← intervalIntegral.integral_of_le hd.le,
    ← intervalIntegral.integral_add_adjacent_intervals
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le hr.le).mpr h₀)
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le hrd.le).mpr h₁)]
  exact mul_le_mul_of_nonneg_left (add_le_add head tail) two_pos.le

lemma Singular.dilate (H : Singular ρ ε c α) {x k : ℝ}
    (hx : 0 < x) (hx' : x < ε) (hk : 1 ≤ k) :
    ρ (x/k) = k ^ α * ρ x := by
  have hk' := zero_lt_one.trans_le hk
  rw [H.power _ ⟨div_pos hx hk',(div_le_self hx.le hk).trans_lt hx'⟩,
    H.power x ⟨hx,hx'⟩, Real.div_rpow hx.le hk'.le]
  rw [div_div_eq_mul_div]
  ring

lemma Singular.small_mass (H : Singular ρ ε c α) (hd : 0 < δ)
    {β k : ℝ} (hb : 0 < β) (he : β < ε) (hk : 1 ≤ k) :
    (∫ t in (0:ℝ)..(β*δ/k), scaled ρ δ t) = k^α / k * (∫ t in (0:ℝ)..β, ρ t) := by
  have hk' := zero_lt_one.trans_le hk
  have hkd := div_pos hk' hd
  calc
    _ = ∫ t in (0:ℝ)..(β*δ/k), k^α / δ * ρ (k/δ*t) := by
      apply intervalIntegral.integral_congr_ae
      apply Filter.Eventually.of_forall
      intro t ht
      rw [uIoc_of_le (by positivity : 0 ≤ β*δ/k)] at ht
      have hp := mul_pos hkd ht.1
      have hle := (mul_le_mul_of_nonneg_left ht.2 hkd.le).trans_eq
        (show k/δ * (β*δ/k) = β by field_simp)
      rw [scaled,show t/δ = k/δ*t/k by field_simp, H.dilate hp (hle.trans_lt he) hk]
      ring
    _ = _ := by
      rw [intervalIntegral.integral_const_mul,intervalIntegral.integral_comp_mul_left ρ hkd.ne',
        mul_zero,show k/δ * (β*δ/k) = β by field_simp,smul_eq_mul]
      field_simp

/-- Two-sided growth at a fixed horizon, with a single pair of
constants for the entire positive spectrum. -/
theorem Singular.bounds (H : Singular ρ ε c α) (hd : 0 < δ) :
    ∃ A B : ℝ, 0 < A ∧ 0 < B ∧ ∀ n : ℤ, 0 < n →
      A * (n:ℝ)^α ≤ factor δ (scaled ρ δ) n ∧
      factor δ (scaled ρ δ) n ≤ B * (n:ℝ)^α := by
  let β := cutoff ε δ
  have hb : 0 < β := cutoff_pos H.radius hd
  have he : β < ε :=
    ((min_le_left _ _).trans (min_le_left _ _)).trans_lt (half_lt_self H.radius)
  have hb' : β < 1 :=
    ((min_le_left _ _).trans (min_le_right _ _)).trans_lt (half_lt_self one_pos)
  have hρ := H.coefficient.trans_le (H.near hb le_rfl he hb'.le).1
  let B := 2 * (2*π * (∫ t in (0:ℝ)..β, ρ t) + ρ β / (π * β * δ^2))
  refine ⟨2*β*ρ β, |B|+1, by positivity, by positivity, ?_⟩
  intro n hn
  have hk : (1:ℝ) ≤ n := by exact_mod_cast (show (1:ℤ) ≤ n by omega)
  have hp := zero_lt_one.trans_le hk
  constructor
  · have hl := H.lower_mode hd le_rfl n hn
    rw [H.dilate hb he hk] at hl
    exact le_trans (le_of_eq (by unfold β; ring)) hl
  · have hr : β*δ/n < δ := by
      rw [div_lt_iff₀ hp]
      exact (mul_lt_of_lt_one_left hd hb').trans_le (le_mul_of_one_le_right hd.le hk)
    have hu := H.upper_at hd (by positivity : 0 < 2*π*n) (by positivity) hr
    rw [H.small_mass hd hb he hk,scaled,
      show β*δ/n/δ = β/n by field_simp,H.dilate hb he hk] at hu
    refine hu.trans (le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right
      (show B ≤ |B|+1 from (le_abs_self _).trans (le_add_of_nonneg_right zero_le_one))
        (Real.rpow_nonneg hp.le α)))
    unfold B
    field_simp

#print axioms Singular.bounds

end NonLocalLib.Application.P6.Scaling
