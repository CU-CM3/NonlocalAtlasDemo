module

public import NonLocalLib.Application.F4FurtherSelected
public import NonLocalLib.Kernel.Pucci
public import Mathlib.MeasureTheory.Constructions.HaarToSphere
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# F4, uniform cost of the quadratic correction

The moment and the far-field integral retain the factor 2−σ. This
allows the estimate to be independent of how close σ is to two.
-/

@[expose] public section
noncomputable section

namespace NonLocalLib.Application.F4.Weak
open MeasureTheory Set Filter Topology Metric Module
open scoped RealInnerProductSpace ContDiff Classical
open Viscosity

variable {n : ℕ}
local notation "X" => Space n
local notation "vol" => (volume : Measure (Space n))


open NonLocalLib.Kernel.Fractional NonLocalLib.Kernel.Pucci
variable [NeZero n] {s σ p R : ℝ}

def bill (σ p R : ℝ) (z : X) :=
  weight σ z * (if ‖z‖ ≤ R then p * ‖z‖^2 else 1)

def polarCost (n : ℕ) (s : ℝ) := (n:ℝ) * V n * (1 + 4/s)
theorem polarCost_pos (n : ℕ) [NeZero n] (hs : 0 < s) : 0 < polarCost n s := by
  have hv := V_pos n
  have hn := NeZero.pos n
  unfold polarCost
  positivity

theorem bill_integral (hs : 0 < σ) (hs' : σ < 2) (hR : 0 < R) :
    Integrable (bill σ p R : X → ℝ) ∧
    (∫ z : X, bill σ p R z) = (n:ℝ) * V n * (p * (R^(2-σ)/(2-σ)) + R^(-σ)/σ) := by
  let G (t : ℝ) := t ^ (-(n:ℝ)-σ) * (if t ≤ R then p * t ^ 2 else 1)
  have hn : 1 ≤ n := NeZero.pos n
  let g (t : ℝ) := t^(n-1) * G t
  have he (t : ℝ) (ht : 0 < t) :
      g t = t^(-1-σ) * (if t ≤ R then p * t ^ 2 else 1) := by
    unfold g G
    rw [← mul_assoc,← Real.rpow_natCast,Nat.cast_sub hn,Nat.cast_one,← Real.rpow_add ht,
      show (n:ℝ) - 1 + (-(n:ℝ)-σ) = -1-σ by ring]
  have h₁ : -1 < 1-σ := by linarith
  have h₂ : -1-σ < -1 := by linarith
  have e₁ : EqOn g (fun t => p * t^(1-σ)) (Ioc 0 R) := by
    intro t ht
    rw [he _ ht.1, ite_eq_left ht.2, mul_left_comm, ← Real.rpow_two,← Real.rpow_add ht.1,
      show -1-σ+2 = 1-σ by ring]
  have e₂ : EqOn g (fun t => t^(-1-σ)) (Ioi R) := by
    intro t ht
    rw [he _ (hR.trans ht), ite_eq_right (not_le.mpr ht), mul_one]
  have i₁ : IntegrableOn g (Ioc 0 R) := by
    rw [integrableOn_congr_fun e₁ measurableSet_Ioc]
    exact ((intervalIntegral.intervalIntegrable_rpow' h₁ (a := 0) (b := R)).1).const_mul _
  have i₂ : IntegrableOn g (Ioi R) := by
    rw [integrableOn_congr_fun e₂ measurableSet_Ioi]
    exact integrableOn_Ioi_rpow_of_lt h₂ hR
  have eq : (bill σ p R : X → ℝ) = fun z => G ‖z‖ := by
    ext z
    simp only [bill,weight,Space,finrank_euclideanSpace_fin,G]
  rw [eq,integrable_fun_norm_addHaar volume,integral_fun_norm_addHaar volume]
  simp only [smul_eq_mul,Space,finrank_euclideanSpace_fin,nsmul_eq_mul]
  rw [← Ioc_union_Ioi_eq_Ioi hR.le]
  refine ⟨i₁.union i₂,?_⟩
  rw [← mul_assoc]
  change (n:ℝ) * V n * (∫ t in Ioc 0 R ∪ Ioi R, g t) = _
  rw [setIntegral_union (Ioc_disjoint_Ioi le_rfl) measurableSet_Ioi i₁ i₂,
    setIntegral_congr_fun measurableSet_Ioc e₁,setIntegral_congr_fun measurableSet_Ioi e₂,
    integral_const_mul,← intervalIntegral.integral_of_le hR.le,
    integral_rpow (Or.inl h₁),integral_Ioi_rpow_of_lt h₂ hR,
    show 1-σ+1 = 2-σ by ring,show -1-σ+1 = -σ by ring,
    Real.zero_rpow (by linarith : 2-σ ≠ 0),sub_zero,neg_div_neg_eq]

theorem bill_control (hs : 0 < s) (hσ : s ≤ σ) (hσ' : σ < 2) (hR : 0 < R)
    (hp : 1 ≤ p) (hrel : 2*p*R^2 = 1) :
    (2-σ) * (∫ z : X, bill σ p R z) ≤ polarCost n s * p * R^(2-σ) := by
  have h := hs.trans_le hσ
  have h' : 0 < 2-σ := by linarith
  have hv := V_pos n
  have hp' : 0 < p := by linarith
  have hr : R^(-σ) = 2*p*R^(2-σ) := by
    rw [sub_eq_add_neg,Real.rpow_add hR,Real.rpow_two,← mul_assoc,hrel,one_mul]
  have hc : (2-σ)*2/σ ≤ 4/s := by
    rw [div_le_div_iff₀ h hs]
    nlinarith [mul_pos h hs]
  rw [(bill_integral h hσ' hR).2,polarCost,hr]
  have hh := mul_le_mul_of_nonneg_right hc
    (show 0 ≤ (n:ℝ) * V n * p * R^(2-σ) by positivity)
  have he : (2-σ) * ((n:ℝ)*V n * (p*(R^(2-σ)/(2-σ)) + 2*p*R^(2-σ)/σ)) =
      (1 + (2-σ)*2/σ) * ((n:ℝ)*V n*p*R^(2-σ)) := by field_simp
  rw [he]
  linarith

#print axioms bill_control

end NonLocalLib.Application.F4.Weak
