module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# N18 · Bonito and Pasciak, arXiv:1307.0888v2, §§3–4

One proof lifts the scalar quadrature error along an orthonormal
eigenbasis. The other evaluates the singular integral in the spatial
error estimate. They address separate approximations.
-/
@[expose] public section
noncomputable section
namespace NonLocalLib.Application.N18Bounds

variable {ι E : Type*} [Fintype ι] [NormedAddCommGroup E] [InnerProductSpace ℝ E]

-- claim: N18-t3-5@2
/-- Theorem 3.5, pp. 16–17. Each quadrature has a reduced scalar value
q on an eigenvalue μ. A common bound B for its scalar errors yields
the same operator norm bound without a dimension factor. The three
different scalar rates and the eigenvector formulas remain inputs. -/
theorem transfer (v : OrthonormalBasis ι ℝ E) (Tβ Q : E →L[ℝ] E)
    (μ : ι → ℝ) (q : ℝ → ℝ) (β B : ℝ) (hB : 0 ≤ B)
    (ht : ∀ i, Tβ (v i) = (μ i ^ β) • v i) (hq : ∀ i, Q (v i) = q (μ i) • v i)
    (bound : ∀ i, |μ i ^ β - q (μ i)| ≤ B) : ‖Tβ - Q‖ ≤ B := by
  apply ContinuousLinearMap.opNorm_le_bound _ hB
  intro x
  let c := fun i => v.repr x i
  have hx : ∑ i, c i • v i = x := v.sum_repr x
  let d := fun i => c i * (μ i ^ β - q (μ i))
  have hd : (Tβ - Q) x = ∑ i, d i • v i := by
    calc
      _ = (Tβ - Q) (∑ i, c i • v i) := congrArg (fun z => (Tβ - Q) z) hx.symm
      _ = _ := by
        rw [map_sum]
        refine Finset.sum_congr rfl ?_
        intro i _
        rw [map_smul]
        change c i • (Tβ (v i) - Q (v i)) = _
        rw [ht, hq, ← sub_smul, smul_smul]
  have iso (a : ι → ℝ) : ‖∑ i, a i • v i‖ ^ 2 = ∑ i, a i ^ 2 := by
    rw [← real_inner_self_eq_norm_sq]
    simpa only [sq, starRingEnd_apply, star_trivial] using
      v.orthonormal.inner_sum a a Finset.univ
  apply le_of_sq_le_sq _ (mul_nonneg hB (norm_nonneg x))
  have normx := iso c
  rw [hx] at normx
  rw [hd, iso, mul_pow, normx, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  unfold d
  rw [mul_pow, mul_comm]
  exact mul_le_mul_of_nonneg_right (sq_le_sq.mpr ((bound i).trans (le_abs_self _)))
    (sq_nonneg _)

#print axioms transfer

def integralFactor (h α β r : ℝ) :=
  ∫ t in h ^ (α / β)..(1 : ℝ), t ^ (-1 + 2 * r)

-- claim: N18-t4-3@2
/-- Theorem 4.3, (51)–(56), pp. 21–22. Starting at t₀ = h^(α/β),
the integral in the middle region gives exactly the borderline log.
Above the threshold it has a bound independent of h, for each positive
gap r = δ−γ (or β−α when β exceeds α). The constant here depends on r.
Resolvent, projection and regularity bounds are outside this step. -/
theorem borderline {h α β : ℝ} (hh : 0 < h) (hs : h ≤ 1)
    (ha : 0 < α) (hb : 0 < β) :
    integralFactor h α β 0 = (α / β) * Real.log (1 / h) ∧
    ∀ r : ℝ, 0 < r → integralFactor h α β r ≤ 1 / (2 * r) := by
  have ht := Real.rpow_pos_of_pos hh (α / β)
  have he := Real.rpow_le_one hh.le hs (div_pos ha hb).le
  constructor
  · have hn : 0 ∉ Set.uIcc (h ^ (α / β)) (1 : ℝ) := by
      rw [Set.uIcc_of_le he]
      exact fun hx => ht.not_ge hx.1
    unfold integralFactor
    simp only [mul_zero, add_zero, Real.rpow_neg_one, ← one_div]
    rw [integral_one_div hn, Real.log_div one_ne_zero ht.ne', Real.log_one,
      Real.log_rpow hh, Real.log_div one_ne_zero hh.ne', Real.log_one]
    ring
  · intro r hr
    unfold integralFactor
    rw [integral_rpow (Or.inl (by linarith)), Real.one_rpow,
      show (-1 : ℝ) + 2 * r + 1 = 2 * r by ring]
    exact div_le_div_of_nonneg_right
      (sub_le_self _ (Real.rpow_nonneg ht.le _)) (by positivity)

#print axioms borderline

end NonLocalLib.Application.N18Bounds
