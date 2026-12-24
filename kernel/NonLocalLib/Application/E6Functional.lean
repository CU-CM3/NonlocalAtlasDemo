module

public import NonLocalLib.Application.E1Best
public import NonLocalLib.Application.E6StepMoment
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# E5 / E6 · The mixed trace and jump energy

The trace term has exponent p = 1 + 1/m. The jump term is quadratic.
A linear source with integrable and bounded data is continuous on
the whole trace space. The midpoint loss of the objective controls
the two components of a minimizing sequence simultaneously.
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.E6Functional
open MeasureTheory Real Filter Topology Set E1Best E6StepMoment
open NonLocalLib.Kernel.ImplicitFlow
open scoped ENNReal RealInnerProductSpace

variable {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {f : X → ℝ} {B p h : ℝ} {q : ℝ≥0∞}

theorem weak_bound (hp : Power p q) (hf : Integrable f μ) (hb : Cap μ f B)
    (w : Lp ℝ q μ) :
    Integrable (fun x => f x*w x) μ ∧
    ‖∫ x, f x*w x ∂μ‖ ≤ (∫ x, |f x| ∂μ) + B*‖w‖^p := by
  have h : ∀ᵐ x ∂μ, ‖f x*w x‖ ≤ |f x|+B*|w x|^p := by
    filter_upwards [hb] with x hx
    have hB : 0 ≤ B := (abs_nonneg _).trans hx
    rw [Real.norm_eq_abs,abs_mul]
    rcases le_total |w x| 1 with h|h
    · exact (mul_le_of_le_one_right (abs_nonneg _) h).trans
        (le_add_of_nonneg_right (by positivity))
    exact (mul_le_mul hx (self_le_rpow_of_one_le h hp.strict.le) (abs_nonneg _) hB).trans
      (le_add_of_nonneg_left (abs_nonneg _))
  have hi := hf.abs.add ((hp.int w).const_mul B)
  have h₁ : Integrable (fun x => f x*w x) μ :=
    hi.mono' (hf.aestronglyMeasurable.mul (Lp.stronglyMeasurable w).aestronglyMeasurable) h
  refine ⟨h₁,(norm_integral_le_integral_norm _).trans ?_⟩
  rw [hp.energy,← integral_const_mul,← integral_add hf.abs ((hp.int w).const_mul B)]
  exact integral_mono_ae h₁.norm hi h

variable [Fact (1 ≤ q)]

theorem source (hp : Power p q) (hf : Integrable f μ) (hb : Cap μ f B) :
    ∃ L : Lp ℝ q μ →L[ℝ] ℝ, ∀ w, L w = ∫ x, f x*w x ∂μ := by
  let T : Lp ℝ q μ →ₗ[ℝ] ℝ :=
    { toFun := fun w => ∫ x, f x*w x ∂μ
      map_add' := by
        intro u v
        rw [← integral_add (weak_bound hp hf hb u).1 (weak_bound hp hf hb v).1]
        apply integral_congr_ae
        filter_upwards [Lp.coeFn_add u v] with x hx
        rw [hx,Pi.add_apply,mul_add]
      map_smul' := by
        intro r u
        simp only [RingHom.id_apply,smul_eq_mul]
        rw [← integral_const_mul]
        apply integral_congr_ae
        filter_upwards [Lp.coeFn_smul r u] with x hx
        rw [hx,Pi.smul_apply,smul_eq_mul,mul_left_comm] }
  have h₀ (w : Lp ℝ q μ) : ‖T w‖ ≤ ((∫ x, |f x| ∂μ) + B) * ‖w‖ := by
    rcases eq_or_ne w 0 with h|h
    · simp [h]
    have hw := norm_pos_iff.mpr h
    have ht := (weak_bound hp hf hb (‖w‖⁻¹ • w)).2
    change ‖T (‖w‖⁻¹ • w)‖ ≤ _ at ht
    rw [map_smul,norm_smul,norm_inv,norm_norm,norm_smul,norm_inv,norm_norm,
      inv_mul_cancel₀ hw.ne',one_rpow,mul_one,inv_mul_le_iff₀ hw,mul_comm] at ht
    exact ht
  exact ⟨T.mkContinuous _ h₀,fun _ => rfl⟩

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {L : Lp ℝ q μ →L[ℝ] ℝ}

abbrev Pair (μ : Measure X) (q : ℝ≥0∞) (H : Type*) := Lp ℝ q μ × H

def cost (p h : ℝ) (L : Lp ℝ q μ →L[ℝ] ℝ) (u : Pair μ q H) :=
  ‖u.1‖^p/p - L u.1 + h/2 * ‖u.2‖^2

def mid (u v : Pair μ q H) := (1/2:ℝ) • (u+v)

omit [InnerProductSpace ℝ H] in
theorem continuous_cost (hp : Power p q) (h : ℝ) (L : Lp ℝ q μ →L[ℝ] ℝ) :
    Continuous (cost (H := H) p h L) := by
  unfold cost
  exact (((continuous_fst.norm.rpow_const fun _ => Or.inr hp.positive.le).div_const p).sub
    (L.continuous.comp continuous_fst)).add
      (continuous_const.mul (continuous_snd.norm.pow 2))

omit [InnerProductSpace ℝ H] in
theorem lower (hp : Power p q) (hh : 0 < h) (L : Lp ℝ q μ →L[ℝ] ℝ) :
    ∃ K : ℝ, ∀ u : Pair μ q H, ‖u.1‖^p/(2*p) - K ≤ cost p h L u := by
  let b := (2*‖L‖)^((p-1)⁻¹)
  have h₀ : 0 ≤ b := by unfold b; positivity
  have h₁ : pressure (p-1) b = 2*‖L‖ := by
    rw [pressure,max_eq_left h₀,max_eq_right (neg_nonpos.mpr h₀),
      zero_rpow (sub_pos.mpr hp.strict).ne',sub_zero]
    exact rpow_inv_rpow (by positivity) (sub_pos.mpr hp.strict).ne'
  refine ⟨b*‖L‖,?_⟩
  intro u
  have ha := support (sub_pos.mpr hp.strict) b ‖u.1‖
  rw [potential,potential,sub_add_cancel,h₁,abs_of_nonneg h₀,abs_norm] at ha
  have h₂ := (le_abs_self (L u.1)).trans (L.le_opNorm _)
  have h₃ := hp.positive
  have h₄ : 0 ≤ b^p/p := by positivity
  have h₅ : 0 ≤ h/2*‖u.2‖^2 := by positivity
  rw [cost,show ‖u.1‖^p/(2*p) = (‖u.1‖^p/p)/2 by ring]
  linarith only [ha,h₂,h₄,h₅]

omit [Fact (1 ≤ q)] in
theorem mid_ae (u v : Pair μ q H) :
    ∀ᵐ x ∂μ, (mid u v).1 x = (u.1 x + v.1 x)/2 := by
  filter_upwards [Lp.coeFn_smul (1/2 : ℝ) (u.1+v.1),Lp.coeFn_add u.1 v.1] with x hx hy
  change ((1/2 : ℝ) • (u.1+v.1)) x = _
  rw [hx,Pi.smul_apply,smul_eq_mul,hy,Pi.add_apply]
  ring

def lack (p : ℝ) (u v : Pair μ q H) :=
  (‖u.1‖^p + ‖v.1‖^p)/2 - ‖(mid u v).1‖^p

theorem lack_nn (hp : Power p q) (u v : Pair μ q H) : 0 ≤ lack p u v := by
  have h₁ : ‖(mid u v).1‖ ≤ (‖u.1‖+‖v.1‖)/2 := by
    change ‖(1/2:ℝ) • (u.1+v.1)‖ ≤ _
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (by norm_num : (0:ℝ) < 1/2)]
    linarith only [norm_add_le u.1 v.1]
  have h₂ := E1Midpoint.nonneg hp.strict ‖u.1‖ ‖v.1‖
  rw [E1Midpoint.loss,abs_norm,abs_norm,abs_of_nonneg (by positivity),sub_nonneg] at h₂
  exact sub_nonneg.mpr ((rpow_le_rpow (norm_nonneg _) h₁ hp.positive.le).trans h₂)

theorem split (p h : ℝ) (L : Lp ℝ q μ →L[ℝ] ℝ) (u v : Pair μ q H) :
    (cost p h L u + cost p h L v)/2 - cost p h L (mid u v) =
      lack p u v / p + (h/8) * dist u.2 v.2 ^ 2 := by
  have ht : L (mid u v).1 = 1/2*(L u.1+L v.1) := by
    change L ((1/2 : ℝ) • (u.1+v.1)) = _
    rw [map_smul,map_add,smul_eq_mul]
  have h₂ : ‖(mid u v).2‖ = (1/2:ℝ)*‖u.2+v.2‖ := by
    change ‖(1/2 : ℝ) • (u.2+v.2)‖ = _
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (by norm_num : (0:ℝ) < 1/2)]
  have he := parallelogram_law_with_norm ℝ u.2 v.2
  rw [cost,cost,cost,ht,h₂,dist_eq_norm,lack]
  linear_combination (-h/8) * he

#print axioms split

end NonLocalLib.Application.E6Functional
