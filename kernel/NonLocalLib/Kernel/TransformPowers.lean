module

public import NonLocalLib.Kernel.TransformScale
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Laplace transforms of nonnegative iid sums

Finite products identify the transform of a second block length by an exact real power of the first.
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Kernel.PositiveTransform

open MeasureTheory Set Filter Topology
open scoped ENNReal
open ProbabilityTheory Real

variable {Ω W : Type*} [MeasurableSpace Ω] [MeasurableSpace W] {P : Measure Ω} {Q : Measure W}
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q] {X : Ω → ℝ} {Y : W → ℝ} {a b : ℝ}
variable {Z : ℕ → Ω → ℝ}

def addends (Z : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) := ∑ j ∈ Finset.range n, Z j ω

omit [IsProbabilityMeasure P] in
theorem power (hm : ∀ j, Measurable (Z j)) (hi : iIndepFun Z P)
    (hd : ∀ j, IdentDistrib (Z j) (Z 0) P P) (hp : ∀ j, ∀ᵐ ω ∂P, 0 ≤ Z j ω)
    (ha : 0 ≤ a) (n : ℕ) : trans P (addends Z n) a = (trans P (Z 0) a)^n := by
  have h : iIndepFun (fun k : Fin n => Z k) P := hi.precomp Fin.val_injective
  have he := h.integral_fun_prod_comp (f := fun _ => test a)
    (fun j => (hm j).aemeasurable) (fun _ => (test a).continuous.aestronglyMeasurable)
  have hu (j : Fin n) : (∫ ω, test a (Z j ω) ∂P) = trans P (Z 0) a :=
    same (hd j) a
  simp_rw [hu] at he
  rw [Finset.prod_const,Finset.card_univ,Fintype.card_fin] at he
  refine Eq.trans ?_ he
  apply integral_congr_ae
  filter_upwards [ae_all_iff.mpr hp] with ω hw
  rw [addends,← Fin.sum_univ_eq_sum_range (fun i => Z i ω),
    eval ha (show 0 ≤ ∑ i : Fin n, Z i ω from Finset.sum_nonneg fun i _ => hw i),Finset.mul_sum,exp_sum]
  exact Finset.prod_congr rfl fun _ _ => (eval ha (hw _)).symm

theorem length_ratio (hm : ∀ j, Measurable (Z j)) (hi : iIndepFun Z P)
    (hd : ∀ j, IdentDistrib (Z j) (Z 0) P P) (hp : ∀ j, ∀ᵐ ω ∂P, 0 ≤ Z j ω)
    (ha : 0 ≤ a) {n : ℕ} (hn : 0 < n) (m : ℕ) :
    trans P (addends Z m) a = trans P (addends Z n) a ^ ((m:ℝ)/(n:ℝ)) := by
  rw [power hm hi hd hp ha,power hm hi hd hp ha,
    ← Real.rpow_natCast_mul (pos (hm 0) a).le,mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr hn.ne'),
    Real.rpow_natCast]

#print axioms length_ratio

end NonLocalLib.Kernel.PositiveTransform
