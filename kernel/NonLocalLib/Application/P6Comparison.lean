module

public import NonLocalLib.Application.P6FullGradient
public import NonLocalLib.Application.P6SmoothLoss
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum

@[expose] public section
noncomputable section

namespace NonLocalLib.Application.P6.Scaling

open MeasureTheory Set Filter Topology NonLocalLib.Kernel.Periodic
open AddCircle (haarAddCircle)

local instance examples_pos : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

/-!
# P6 · Two explicit normalized kernels on the unit period

The family below interpolates between the power singularity of Assumption 1
and the constant-ratio counterexample of p. 10. The value at the origin
is immaterial for normalization. The profile is zero at both endpoints.
-/

namespace Examples

def profile (q x : ℝ) := if |x| < 1 then ((q+1)/2) * |x|^q else 0

theorem supported (q x : ℝ) (h : x ∉ Ioo (-1:ℝ) 1) : profile q x = 0 :=
  ite_eq_right (fun j => h (abs_lt.mp j))

theorem on_pos (q : ℝ) {x : ℝ} (h : x ∈ Ioo (0:ℝ) 1) :
    profile q x = ((q+1)/2) * x^q := by
  rw [profile,abs_of_pos h.1,ite_eq_left h.2]

theorem normalized {q : ℝ} (hq : -1 < q) : Profile (profile q) := by
  have p : 0 < q+1 := by linarith
  have even : Function.Even (profile q) := fun x => by simp [profile]
  refine ⟨even,?_,?_⟩
  · intro x _
    unfold profile
    split <;> positivity
  have half : (∫ x in (0:ℝ)..1, profile q x) = 1/2 := by
    rw [intervalIntegral.integral_congr_Ioo_of_le zero_le_one (show
      EqOn (profile q) (fun x => ((q+1)/2) * x^q) (Ioo (0:ℝ) 1)
      from fun _ h => on_pos q h),intervalIntegral.integral_const_mul,
      integral_rpow (Or.inl hq), Real.one_rpow, Real.zero_rpow p.ne',sub_zero]
    field_simp
  have other : (∫ x in (-1:ℝ)..0, profile q x) = 1/2 := by
    have e := intervalIntegral.integral_comp_neg (a := (0:ℝ)) (b := 1) (profile q)
    simp only [neg_zero,show ∀ x, profile q (-x) = profile q x from even] at e
    exact e.symm.trans half
  have i := intervalIntegral.intervalIntegrable_of_integral_ne_zero
    (other.trans_ne (by norm_num))
  have j := intervalIntegral.intervalIntegrable_of_integral_ne_zero
    (half.trans_ne (by norm_num))
  rw [← intervalIntegral.integral_add_adjacent_intervals i j,other,half]
  norm_num

theorem coerciveProfile {α : ℝ} (ha : α ∈ Ioo (0:ℝ) 1) :
    Singular (profile (-α)) 1 ((-α+1)/2) α := by
  have p := ha.1
  have q := ha.2
  have c : 0 < (-α+1)/2 := by linarith
  have e (x : ℝ) (h : x ∈ Ioo (0:ℝ) 1) :
      profile (-α) x = ((-α+1)/2)/x^α := by
    rw [on_pos _ h,Real.rpow_neg h.1.le,div_eq_mul_inv _ (x^α)]
  refine ⟨normalized (by linarith),zero_lt_one,c,ha,?_,e⟩
  intro x hx y hy h
  change profile (-α) y / y ≤ profile (-α) x / x
  rw [e _ hx,e _ hy,div_div _ (y^α) y,div_div _ (x^α) x]
  exact div_le_div_of_nonneg_left c.le
    (mul_pos (Real.rpow_pos_of_pos hx.1 _) hx.1)
    (mul_le_mul (Real.rpow_le_rpow hx.1.le h p.le) h hx.1.le
      (Real.rpow_nonneg hy.1.le _))

theorem linearProfile {δ : ℝ} (hd : 0 < δ) :
    IntegrableOn (fun z => scaled (profile 1) δ z / z) (Ioo (0:ℝ) δ) := by
  refine (integrableOn_const (μ := volume) (C := (1:ℝ)/(δ*δ))
      measure_Ioo_lt_top.ne).congr_fun ?_ measurableSet_Ioo
  intro z hz
  have h : z/δ ∈ Ioo (0:ℝ) 1 := ⟨div_pos hz.1 hd,(div_lt_one hd).mpr hz.2⟩
  change (1:ℝ)/(δ*δ) = scaled (profile 1) δ z / z
  rw [scaled,on_pos _ h,Real.rpow_one]
  have zp := hz.1
  field_simp
  ring

-- claim: P6-result-1@2
/-- Section 5, Theorem 3 and p. 10. Both profiles meet all of (3.1).
One yields control on the completed scalar graph at every bounded horizon,
the other fails even on real mean-zero smooth fields at any fixed horizon. -/
theorem contrast {α D : ℝ} (ha : α ∈ Ioo (0:ℝ) 1) (hD : 0 < D) :
    Profile (profile (-α)) ∧ Profile (profile 1) ∧
    (∀ x ∉ Ioo (-1:ℝ) 1, profile (-α) x = 0 ∧ profile 1 x = 0) ∧
    (∃ C : ℝ, 0 < C ∧ ∀ δ > 0, δ ≤ D →
      ∀ p ∈ closure (originalGraph δ (profile (-α))),
        (∫ x, ‖p.1 x‖^2 ∂haarAddCircle) ≤ C * ∫ x, ‖p.2 x‖^2 ∂haarAddCircle) ∧
    (∀ δ > 0, ∀ c : ℝ, 0 < c → ∀ N : ℕ, ∃ n : ℕ, N < n ∧
      let u := cosine n
      (∀ j : ℕ, ContDiff ℝ j (fun r : ℝ => u (r:Torus))) ∧
      (∀ x, IntervalIntegrable (increment (scaled (profile 1) δ) u x) volume (-δ) δ) ∧
      Continuous (fullGradient δ (scaled (profile 1) δ) u) ∧
      (∫ x, u x ∂haarAddCircle) = 0 ∧
      (∫ x, u x ^ 2 ∂haarAddCircle) = 1/2 ∧
      energy δ (scaled (profile 1) δ) u < c * ∫ x, u x ^ 2 ∂haarAddCircle) :=
  ⟨(coerciveProfile ha).toProfile,normalized (by norm_num),
    fun x h => ⟨supported _ x h,supported _ x h⟩,originalPoincare (coerciveProfile ha) hD,
    fun _ hd => (highFrequency hd (linearProfile hd)).2⟩

#print axioms contrast

end Examples
end NonLocalLib.Application.P6.Scaling
end
