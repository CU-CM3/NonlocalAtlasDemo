module

public import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Approximating a scaled force near zero strain

Control the error by an arbitrarily small multiple of the quadratic
energy. No upper bound on the individual strains is assumed.
-/

@[expose] public section
noncomputable section

namespace NonLocalLib.Kernel.BondLimit
open Set Filter Topology

theorem smallStrain {a : ℝ → ℝ} {M τ : ℝ}
    (hc : ContinuousWithinAt a (Ici 0) 0) (hb : ∀ s ≥ 0, |a s| ≤ M) (ht : 0 < τ) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ s ∈ Icc 0 δ, ∀ r : ℝ,
      |a (s*r^2)*r - a 0*r| ≤ τ * (1 + r^2) := by
  obtain ⟨η,hη,h⟩ := Metric.continuousWithinAt_iff.mp hc τ ht
  have hm : 0 ≤ M := (abs_nonneg _).trans (hb 0 le_rfl)
  let R := 1 + 2*M/τ
  have hr : 0 < R := by unfold R; positivity
  have hR : 2*M ≤ τ*R := by
    unfold R
    rw [mul_add,mul_div_cancel₀ _ ht.ne']
    linarith
  refine ⟨η/2/R^2,by positivity,fun s hs r => ?_⟩
  rw [← sub_mul,abs_mul]
  obtain ⟨sn,sp⟩ := hs
  have ns := mul_nonneg sn (sq_nonneg r)
  rcases le_total |r| R with l|l
  · have small : dist (s*r^2) 0 < η := by
      rw [Real.dist_eq,sub_zero,abs_of_nonneg ns]
      have A := (le_div_iff₀ (sq_pos_of_pos hr)).mp sp
      have B : r^2 ≤ R^2 := by simpa using pow_le_pow_left₀ (abs_nonneg r) l 2
      exact (mul_le_mul_of_nonneg_left B sn).trans_lt (by linarith)
    have hh := h (show s*r^2 ∈ Ici 0 from ns) small
    rw [Real.dist_eq] at hh
    have bd : |r| ≤ 1+r^2 := by
      rw [abs_le]
      constructor <;> nlinarith [sq_nonneg (r-1),sq_nonneg (r+1)]
    exact mul_le_mul hh.le bd (abs_nonneg _) ht.le
  · have b := (abs_sub (a (s*r^2)) (a 0)).trans (add_le_add (hb _ ns) (hb 0 le_rfl))
    have c : |a (s*r^2) - a 0| ≤ τ * |r| :=
      le_trans (by linarith : |a (s*r^2)-a 0| ≤ τ*R) (mul_le_mul_of_nonneg_left l ht.le)
    apply (mul_le_mul_of_nonneg_right c (abs_nonneg _)).trans
    rw [mul_assoc,← sq,sq_abs]
    exact mul_le_mul_of_nonneg_left (by linarith) ht.le

#print axioms smallStrain
end NonLocalLib.Kernel.BondLimit
