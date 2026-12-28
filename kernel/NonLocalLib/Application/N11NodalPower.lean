module

public import NonLocalLib.Application.N11CriticalEnergy
public import Mathlib.MeasureTheory.Group.Integral
public import Mathlib.Analysis.MeanInequalities
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# N11 · Critical mass controls the locally weighted nodal powers

Assign one incident triangle or simplex to each free vertex. If u is
affine on that cell, then u at the vertex is twice the value at the
midpoint minus the value at the other end. This estimate is uniform
in the shape of the cells and needs no global quasi-uniformity.
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.N11.Critical

open MeasureTheory Real Filter Finset
open scoped ENNReal Classical

variable {d : ℕ} {t p a : ℝ} {u : Space d → ℝ} {S : Set (Space d)}

def half (v x : Space d) : Space d := (2:ℝ)⁻¹ • (x+v)

theorem midpoint_power (hp : 0 < p) (a b c : ℝ) (h : 2*b = a+c) :
    |c|^p ≤ (4:ℝ)^p * (|a|^p + |b|^p) := by
  have hc : |c| ≤ |a| + 2*|b| := by
    rw [show c=2*b-a by linarith]
    have hx := abs_sub (2*b) a
    rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)] at hx
    linarith
  rcases le_total |a| |b| with h|h
  · refine (rpow_le_rpow (abs_nonneg c) (show |c| ≤ 4*|b| by linarith [abs_nonneg b]) hp.le).trans ?_
    rw [mul_rpow (by norm_num) (abs_nonneg _)]
    exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (by positivity)) (by positivity)
  refine (rpow_le_rpow (abs_nonneg c) (show |c| ≤ 4*|a| by linarith [abs_nonneg a]) hp.le).trans ?_
  rw [mul_rpow (by norm_num) (abs_nonneg _)]
  exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (by positivity)) (by positivity)

def nodalCost (d : ℕ) (p : ℝ) := (4:ℝ)^p * (1+(2:ℝ)^d)

theorem one_node (hp : 0 < p) (hi : Integrable (fun x => |u x|^p) volume)
    (v : Space d) (hs : MeasurableSet S) (hf : volume S ≠ ⊤)
    (hm : ∀ x ∈ S, half v x ∈ S ∧ 2*u (half v x) = u x+a) :
    volume.real S * |a|^p ≤ nodalCost d p * ∫ x in S, |u x|^p := by
  let f := S.indicator fun x => |u x|^p
  have hi' : Integrable f volume := hi.indicator hs
  have hj : Integrable (fun x => f (half v x)) volume :=
    (hi'.comp_smul (by norm_num : (2:ℝ)⁻¹ ≠ 0)).comp_add_right v
  have nonneg (x) : 0 ≤ f x := by
    unfold f Set.indicator
    split <;> positivity
  have h₁ := ((hi'.add hj).const_mul ((4:ℝ)^p))
  have h₂ := setIntegral_mono_on (f:=fun _ => |a|^p)
    (integrableOn_const hf) h₁.integrableOn hs (by
      intro x hx
      obtain ⟨hmem,hx'⟩ := hm x hx
      change |a|^p ≤ (4:ℝ)^p * (f x + f (half v x))
      rw [show f x=|u x|^p from Set.indicator_of_mem hx _,
        show f (half v x)=|u (half v x)|^p from Set.indicator_of_mem hmem _]
      exact midpoint_power hp _ _ _ hx')
  rw [setIntegral_const,smul_eq_mul] at h₂
  have h₃ : (∫ x, f (half v x)) = (2:ℝ)^d * ∫ x, f x := by
    rw [show (fun x => f (half v x)) = (fun x => f ((2:ℝ)⁻¹ • (x+v))) from rfl,
      integral_add_right_eq_self (fun x => f ((2:ℝ)⁻¹ • x)) v,
      Measure.integral_comp_inv_smul_of_nonneg volume f (by norm_num : (0:ℝ) ≤ 2),
      finrank_euclideanSpace_fin,smul_eq_mul]
  refine h₂.trans ((setIntegral_le_integral h₁ (Eventually.of_forall fun x =>
    mul_nonneg (by positivity) (add_nonneg (nonneg x) (nonneg (half v x))))).trans_eq ?_)
  simp only [Pi.add_apply]
  rw [integral_const_mul,integral_add hi' hj,h₃,nodalCost,← integral_indicator hs]
  change (4:ℝ)^p * ((∫ x, f x) + (2:ℝ)^d * ∫ x, f x) = _ * (∫ x, f x)
  ring

variable {ι : Type*} [Fintype ι]

theorem patch_sum (T : ι → Set (Space d)) (m : ℕ) (hs : ∀ i, MeasurableSet (T i))
    (hover : ∀ᵐ x ∂volume, #{i | x ∈ T i} ≤ m)
    (hi : Integrable (fun x => |u x|^p) volume) :
    (∑ i, ∫ x in T i, |u x|^p) ≤ (m:ℝ) * moment p u := by
  let f := fun i => (T i).indicator fun x => |u x|^p
  have hf (i) (_ : i ∈ univ) : Integrable (f i) volume := hi.indicator (hs i)
  simp_rw [← integral_indicator (hs _)]
  rw [← integral_finsetSum _ hf,moment,← integral_const_mul]
  refine integral_mono_ae (integrable_finsetSum _ hf) (hi.const_mul _) ?_
  filter_upwards [hover] with x hx
  change (∑ i, (T i).indicator (fun y => |u y|^p) x) ≤ (m:ℝ)*|u x|^p
  rw [sum_indicator_eq_sum_filter univ (fun _ y => |u y|^p) T (fun _ => x),
    sum_const,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast hx) (by positivity)

theorem concave_card {α : ℝ} (hα : 0 < α) (h1 : α ≤ 1)
    (f : ι → ℝ) (hf : ∀ i, 0 ≤ f i) :
    (∑ i, f i ^ α) ≤ (Fintype.card ι : ℝ)^(1-α) * (∑ i, f i)^α := by
  have hm := rpow_sum_le_const_mul_sum_rpow_of_nonneg univ
    ((one_le_inv₀ hα).mpr h1) (f:=fun i => f i ^ α) (fun i _ => by have := hf i; positivity)
  simp_rw [rpow_rpow_inv (hf _) hα.ne',card_univ] at hm
  have hnn : 0 ≤ ∑ i, f i ^ α :=
    sum_nonneg fun i _ => rpow_nonneg (hf i) _
  have hv := rpow_le_rpow (rpow_nonneg hnn _) hm hα.le
  rw [rpow_inv_rpow hnn hα.ne',mul_rpow (by positivity)
    (sum_nonneg fun i _ => hf i),← rpow_mul (by positivity),
    show (α⁻¹ - 1)*α = 1-α by field_simp] at hv
  exact hv

#print axioms one_node
#print axioms patch_sum
#print axioms concave_card

end NonLocalLib.Application.N11.Critical
