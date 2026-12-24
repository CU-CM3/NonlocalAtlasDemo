module

public import NonLocalLib.Application.P6MonotoneTail
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# P6 · A uniform positive lower bound for all nonzero modes

Du and Tian, arXiv:1710.05119v1 (2017), Assumption 1, Theorem 3,
PDF pp. 10–11. The power law is required only near the origin.
The cutoff at the single endpoint does not change the integral.
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.P6.Scaling
open MeasureTheory Set NonLocalLib.Kernel.Periodic
open scoped Real

variable {δ ε c α D : ℝ} {ρ : ℝ → ℝ}

structure Singular (ρ : ℝ → ℝ) (ε c α : ℝ) : Prop extends Profile ρ where
  radius : 0 < ε
  coefficient : 0 < c
  exponent : α ∈ Ioo (0:ℝ) 1
  decreasing : AntitoneOn (fun s => ρ s / s) (Ioo (0:ℝ) 1)
  power : ∀ s ∈ Ioo (0:ℝ) ε, ρ s = c / s^α

def ratio (ρ : ℝ → ℝ) (δ t : ℝ) :=
  if t < δ then scaled ρ δ t / t else 0

lemma ratio_ae (ρ : ℝ → ℝ) (δ : ℝ) :
    ratio ρ δ =ᵐ[volume.restrict (Ioc (0:ℝ) δ)] fun t => scaled ρ δ t / t := by
  rw [← Measure.restrict_congr_set Ioo_ae_eq_Ioc]
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
  exact ite_eq_left ht.2

lemma Singular.antitone (H : Singular ρ ε c α) (hd : 0 < δ) :
    AntitoneOn (ratio ρ δ) (Ioc (0:ℝ) δ) := by
  intro x hx y hy hxy
  unfold ratio
  by_cases hy' : y < δ
  · have hx' := hxy.trans_lt hy'
    rw [ite_eq_left hx',ite_eq_left hy']
    have hm := H.decreasing
      (show x/δ ∈ Ioo (0:ℝ) 1 from ⟨div_pos hx.1 hd,(div_lt_one hd).mpr hx'⟩)
      (show y/δ ∈ Ioo (0:ℝ) 1 from ⟨div_pos hy.1 hd,(div_lt_one hd).mpr hy'⟩)
      (div_le_div_of_nonneg_right hxy hd.le)
    unfold scaled
    have hx₀ := hx.1
    have hy₀ := hy.1
    field_simp at hm ⊢
    exact hm
  · rw [ite_eq_right hy']
    split
    · exact div_nonneg ((H.halfMass hd).nonneg x hx) hx.1.le
    · exact le_rfl

lemma Singular.near (H : Singular ρ ε c α) {x y : ℝ} (hx : 0 < x) (hxy : x ≤ y)
    (hy : y < ε) (hy' : y ≤ 1) : c ≤ ρ y ∧ ρ y ≤ ρ x := by
  have hp := hx.trans_le hxy
  rw [H.power y ⟨hp,hy⟩,H.power x ⟨hx,hxy.trans_lt hy⟩]
  have ha := H.exponent.1.le
  exact ⟨le_div_iff₀ (Real.rpow_pos_of_pos hp α) |>.mpr
    (mul_le_of_le_one_right H.coefficient.le (Real.rpow_le_one hp.le hy' ha)),
    div_le_div_of_nonneg_left H.coefficient.le (Real.rpow_pos_of_pos hx α)
      (Real.rpow_le_rpow hx.le hxy ha)⟩

lemma Singular.gap (H : Singular ρ ε c α) (hd : 0 < δ) {a r : ℝ}
    (ha : 0 < a) (hr : 0 < r) (hd' : r < δ) (he : r/δ < ε) (har : a*r ≤ π/2)
    (t : ℝ) (ht : t ∈ Ioc (0:ℝ) (r/2)) :
    scaled ρ δ r * a / π ≤
      ratio ρ δ t * Real.sin (a*t) - ratio ρ δ r * Real.sin (a*t) := by
  have ht₀ := ht.1
  have ht' := ht.2.trans (half_le_self hr.le)
  have hh := H.near (div_pos ht₀ hd) (div_le_div_of_nonneg_right ht' hd.le) he
    ((div_le_one hd).mpr hd'.le)
  have hp : 0 < scaled ρ δ r := div_pos (H.coefficient.trans_le hh.1) hd
  have hq : scaled ρ δ r ≤ scaled ρ δ t := div_le_div_of_nonneg_right hh.2 hd.le
  have h₁ : scaled ρ δ r / (2*t) ≤ ratio ρ δ t - ratio ρ δ r := by
    rw [ratio,ratio,ite_eq_left (ht'.trans_lt hd'),ite_eq_left hd']
    have h₀ := div_le_div_of_nonneg_left hp.le (mul_pos two_pos ht₀)
      (show 2*t ≤ r by linarith only [ht.2])
    have h₂ := div_le_div_of_nonneg_right hq ht₀.le
    rw [show scaled ρ δ r / (2*t) = scaled ρ δ r / t / 2 by ring] at h₀ ⊢
    linarith only [h₀,h₂]
  rw [← sub_mul]
  have h₂ := Real.mul_le_sin (mul_pos ha ht₀).le
    ((mul_le_mul_of_nonneg_left ht' ha.le).trans har)
  exact le_trans (le_of_eq (show scaled ρ δ r * a / π =
    scaled ρ δ r / (2*t) * (2 / π * (a*t)) by field_simp))
    (mul_le_mul h₁ h₂ (by positivity) ((by positivity : 0 ≤ scaled ρ δ r / (2*t)).trans h₁))

lemma Singular.lower_at (H : Singular ρ ε c α) (hd : 0 < δ) {a r : ℝ}
    (ha : 0 < a) (hr : 0 < r) (hd' : r < δ) (he : r/δ < ε) (har : a*r ≤ π/2) :
    r * (scaled ρ δ r * a / π) ≤ sineMoment δ (fun t => scaled ρ δ t / t) a := by
  have eq : (fun t => ratio ρ δ t * Real.sin (a*t)) =ᵐ[volume.restrict (Ioc 0 δ)]
      fun t => scaled ρ δ t / t * Real.sin (a*t) := by
    filter_upwards [ratio_ae ρ δ] with t ht
    exact congrArg (fun y => y * Real.sin (a*t)) ht
  have hi := ((H.halfMass hd).integrable_ratio a).congr_fun_ae eq.symm
  rw [sineMoment,← integral_congr_ae eq]
  exact sine_lower ha hr hd'.le har (by simp [ratio])
    (H.antitone hd) hi (H.gap hd ha hr hd' he har)

def cutoff (ε D : ℝ) := min (min (ε/2) (1/2)) (1/(4*D))

lemma cutoff_pos (he : 0 < ε) (hD : 0 < D) : 0 < cutoff ε D := by
  unfold cutoff
  positivity

/-- Test at radius βδ/k. Its phase is uniformly in the first quarter
wave and the rescaled radius is always in the power-law region. -/
theorem Singular.lower_mode (H : Singular ρ ε c α) (hd : 0 < δ) (hD : δ ≤ D)
    (n : ℤ) (hn : 0 < n) :
    2 * cutoff ε D * ρ (cutoff ε D / n) ≤ factor δ (scaled ρ δ) n := by
  let β := cutoff ε D
  have hD' := hd.trans_le hD
  have hb : 0 < β := cutoff_pos H.radius hD'
  have he : β < ε :=
    ((min_le_left _ _).trans (min_le_left _ _)).trans_lt (half_lt_self H.radius)
  have hb' : β < 1 :=
    ((min_le_left _ _).trans (min_le_right _ _)).trans_lt (half_lt_self one_pos)
  have hbn : β ≤ 1/(4*D) := min_le_right _ _
  have hk : (1:ℝ) ≤ n := by exact_mod_cast (show (1:ℤ) ≤ n by omega)
  have hk' := zero_lt_one.trans_le hk
  have hm : β / n ≤ β := div_le_self hb.le hk
  let r := β*δ/n
  have hr : 0 < r := by unfold r; positivity
  have hr' : r / δ = β / n := by unfold r; field_simp
  have hx : r < δ := (div_lt_one hd).mp (by rw [hr']; exact hm.trans_lt hb')
  have ha : 2*π*n*r ≤ π/2 := by
    have hsmall : β * δ ≤ 1/4 := by
      refine (mul_le_mul hbn hD hd.le (by positivity)).trans_eq ?_
      field_simp
    rw [show 2*π*n*r = 2*π*(β*δ) by unfold r; field_simp]
    exact (mul_le_mul_of_nonneg_left hsmall (by positivity : 0 ≤ 2*π)).trans_eq (by ring)
  have hl := H.lower_at hd (by positivity : 0 < 2*π*n) hr hx
    (hr'.trans_lt (hm.trans_lt he)) ha
  rw [scaled,hr'] at hl
  refine le_trans (le_of_eq ?_) hl
  unfold r β
  field_simp

#print axioms Singular.lower_mode

end NonLocalLib.Application.P6.Scaling
