module

public import NonLocalLib.Application.N10Mesh
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Derive both spectral ratios from local and embedding data, without
assuming raw or scaled matrix spectral estimates. -/

@[expose] public section
noncomputable section
open MeasureTheory
open scoped RealInnerProductSpace
namespace NonLocalLib.Application.N10.Scaling

variable {E ι Ω : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [Fintype ι] [Nonempty ι] [MeasurableSpace Ω] {μ : Measure Ω}
  {A D : E →ₗ[ℝ] E} {d s lo hi M c C : ℝ}

-- claim: N10-result-6@2
/-- Survey §12.2, p. 73. Ratios of any two eigenvalues, in particular
the extreme ratio. The scaled problem is a generalized eigenproblem
in the positive diagonal metric. M counts the hats active on a pair.
The critical exponent and counting factor are explicit. -/
theorem graded (T : Family E ι Ω μ A D d s lo hi M c C)
    (hs : 0 < s) (hd : 2*s < d) (hl : 0 < lo) (hh : 0 < hi) (hM : 0 < M)
    (hc : 0 < c) (hC : 0 < C) :
    (∀ r t, Pair A LinearMap.id r → Pair A LinearMap.id t →
      r / t ≤ M*C/c * (hi/lo)^(d-2*s) * (Fintype.card ι : ℝ) ^ (2*s/d)) ∧
    (∀ r t, Pair A D r → Pair A D t →
      r / t ≤ M*C/c * (Fintype.card ι : ℝ) ^ (2*s/d)) := by
  let q := (Fintype.card ι : ℝ) ^ (2*s/d)
  let m := d - 2*s
  have hq : 0 < q := by unfold q; positivity
  have w : 0 < lo^m := by positivity
  have a : 0 < c/q := by positivity
  have l (x : E) : c/q * T.mass x ≤ ⟪A x,x⟫ := by
    rw [div_mul_eq_mul_div,div_le_iff₀ hq,mul_comm _ q]
    exact T.lower hl hs hd hc x
  have raw (x : E) : c/q * lo^m * ⟪x,x⟫ ≤ ⟪A x,x⟫ ∧
      ⟪A x,x⟫ ≤ M * C * hi^m * ⟪x,x⟫ := by
    obtain ⟨i,j⟩ := T.size hl hd x
    obtain ⟨r,t⟩ := T.comparison x
    constructor
    · rw [mul_assoc]
      exact (mul_le_mul_of_nonneg_left i a.le).trans (l x)
    · rw [mul_assoc,mul_assoc]
      exact r.trans (mul_le_mul_of_nonneg_left
        (t.trans (mul_le_mul_of_nonneg_left j hC.le)) hM.le)
  have posD : ∀ x, x ≠ 0 → 0 < ⟪D x,x⟫ := by
    intro x hx
    have p := mul_pos (mul_pos a w) (real_inner_self_pos.mpr hx)
    have u := p.trans_le ((raw x).1.trans (T.comparison x).1)
    exact pos_of_mul_pos_right u hM.le
  have scaled (x : E) : (c/q)/C * ⟪D x,x⟫ ≤ ⟪A x,x⟫ ∧
      ⟪A x,x⟫ ≤ M * ⟪D x,x⟫ := by
    refine ⟨?_,(T.comparison x).1⟩
    refine (mul_le_mul_of_nonneg_left (T.comparison x).2
      (show 0 ≤ c/q/C from by positivity)).trans ?_
    rw [← mul_assoc,div_mul_cancel₀ _ hC.ne']
    exact l x
  constructor
  · intro r t u v
    have ip : ∀ x, x ≠ (0:E) → 0 < ⟪(LinearMap.id : E →ₗ[ℝ] E) x,x⟫ :=
      fun _ hx => real_inner_self_pos.mpr hx
    refine (spread (mul_pos a w) (show 0 < M*C*hi^m from by positivity)
      ip raw r t u v).trans_eq ?_
    change _ = M*C/c * (hi/lo)^m * q
    rw [Real.div_rpow hh.le hl.le]
    field_simp
  · intro r t u v
    refine (spread (div_pos a hC) hM posD scaled r t u v).trans_eq ?_
    change _ = M*C/c * q
    field_simp

#print axioms graded
end NonLocalLib.Application.N10.Scaling
