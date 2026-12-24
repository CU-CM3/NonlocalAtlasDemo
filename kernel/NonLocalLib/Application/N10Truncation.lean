module

public import NonLocalLib.Application.N10Weak
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Exponential truncation in the trace and slice realization of (7.2).
The constant is explicit and independent of the truncation height. -/

@[expose] public section

noncomputable section
open Real MeasureTheory
open scoped RealInnerProductSpace

namespace NonLocalLib.Application.N10.Cylinder

variable {E X H G : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup X] [InnerProductSpace ℝ X]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [NormedAddCommGroup G]
  [NormedSpace ℝ G] {μ : Measure ℝ} {Z k : ℝ}

lemma cutoff_cost (hk : 0 < k) {p q : ℝ} (hp : |p| ≤ 1) (hq : |q| ≤ 2)
    (x : X) (y b : H) (gap : k * ‖b‖ ≤ ‖x‖) :
    ‖p • x‖^2 + ‖p • y + q • b‖^2 ≤
      (2 + 8 / k^2) * (‖x‖^2 + ‖y‖^2) := by
  have h1 : ‖p • x‖ ≤ ‖x‖ := by
    rw [norm_smul,Real.norm_eq_abs]
    simpa using mul_le_mul_of_nonneg_right hp (norm_nonneg x)
  have h2 : ‖p • y + q • b‖ ≤ ‖y‖ + 2*‖b‖ := by
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs]
    exact add_le_add (by simpa using mul_le_mul_of_nonneg_right hp (norm_nonneg y))
      (mul_le_mul_of_nonneg_right hq (norm_nonneg b))
  have h3 : 8 * ‖b‖^2 ≤ 8 / k^2 * (‖x‖^2 + ‖y‖^2) := by
    have h := pow_le_pow_left₀ (by positivity) gap 2
    rw [mul_pow] at h
    rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity : 0 < k^2)]
    linarith only [h,sq_nonneg ‖y‖]
  refine (add_le_add (pow_le_pow_left₀ (norm_nonneg _) h1 2)
    (pow_le_pow_left₀ (norm_nonneg _) h2 2)).trans ?_
  rw [add_mul]
  linarith only [h3,sq_nonneg (‖y‖ - 2*‖b‖),sq_nonneg ‖x‖]

namespace Slices

variable (S : Slices E X H G μ Z k)

lemma cut (hk : 0 < k) (hz : 1 ≤ Z) (u : E) :
    ∀ᵐ z ∂μ, (z < Z/2 → S.energy (S.multiply (tail Z) u) z = 0) ∧
      S.energy (S.multiply (tail Z) u) z ≤ (2 + 8/k^2) * S.energy u z := by
  filter_upwards [S.gap u,S.product (piecewise hz) u] with z h hp
  simp only [energy,hp.1,hp.2]
  constructor
  · intro a
    simp [tail_low hz a.le,slope, a.not_gt]
  · exact cutoff_cost hk (tail_bounds hz z).1 (tail_bounds hz z).2 _ _ _ h

lemma apriori (u : E) (g : G →L[ℝ] ℝ) (weak : ∀ v, ⟪u,v⟫ = g (S.tr v)) :
    (∫ z, S.energy u z ∂μ) ≤ (‖g‖*‖S.tr‖)^2 := by
  rw [← S.normSq]
  have b : ‖u‖^2 ≤ ‖g‖*‖S.tr‖*‖u‖ := by
    rw [← real_inner_self_eq_norm_sq,weak,mul_assoc]
    exact (le_abs_self _).trans ((g.le_opNorm (S.tr u)).trans
      (mul_le_mul_of_nonneg_left (S.tr.le_opNorm u) (norm_nonneg g)))
  nlinarith only [b,sq_nonneg (‖g‖*‖S.tr‖ - ‖u‖)]

-- claim: N10-result-4@2
/-- Survey §7.1. Compare solutions of the full and truncated variational
equations, with spectral gap k = √λ₀. The base functional g includes
the extension factor dₛ. The assumptions are the energy space laws,
including the product rule for bounded piecewise C¹ multipliers.
No exponential moment, tail bound or cutoff estimate is assumed. -/
theorem truncation (hk : 0 < k) (hz : 1 ≤ Z) (g : G →L[ℝ] ℝ)
    (u uZ : E) (member : uZ ∈ S.M)
    (weak : ∀ v, ⟪u,v⟫ = g (S.tr v))
    (restricted : ∀ v ∈ S.M, ⟪uZ,v⟫ = g (S.tr v)) :
    ‖u-uZ‖ ≤ √(2 * (2 + 8 / k^2)) * exp (-k*Z/4) * (‖g‖ * ‖S.tr‖) := by
  let d := S.multiply (tail Z) u
  let v := u - d
  have hm : v ∈ S.M := S.top (piecewise hz) (fun _ h => tail_high hz h) u
  have ho : ⟪u-uZ,uZ-v⟫ = 0 := by
    rw [inner_sub_left, weak, restricted _ (S.M.sub_mem member hm), sub_self]
  obtain ⟨a,b,c⟩ := S.exponential_test hk hz u g weak
  have he : ∀ᵐ z ∂μ, 0 ≤ S.energy u z :=
    Filter.Eventually.of_forall fun z => by unfold energy; positivity
  have cost : ‖u-v‖^2 = ∫ z, S.energy d z ∂μ := by
    dsimp only [v]
    rw [sub_sub_cancel,S.normSq]
  exact quarter hk (B := 2 + 8 / k^2) (by positivity) (by positivity)
    u uZ v ho (S.integrable u) (S.integrable d) he a b (S.crossing hk u) c
    (S.apriori u g weak) cost (S.cut hk hz u)

#print axioms truncation
end Slices
end NonLocalLib.Application.N10.Cylinder
