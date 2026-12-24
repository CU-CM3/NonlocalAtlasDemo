module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Tactic.Ring

/-!
# Stability and exactness for finite quadrature

A rule acts on values indexed by a finite set. Thus kernels, polynomial samples
and Taylor remainders can all use the same estimate. Nodes are not required to
be distinct. The sharp constant below is for *independent* nodal values.
-/

@[expose] public section

noncomputable section
namespace NonLocalLib.Kernel.Quadrature

variable {ι : Type*}

/-- Weighted sum on the active index set. Use `f ∘ x` to sample a function at nodes `x`. -/
def eval (s : Finset ι) (w f : ι → ℝ) : ℝ := ∑ i ∈ s, w i * f i

/-- Sum of absolute weights. No positivity or constant reproduction is assumed. -/
def variation (s : Finset ι) (w : ι → ℝ) : ℝ := ∑ i ∈ s, |w i|

theorem variation_nonneg (s : Finset ι) (w : ι → ℝ) : 0 ≤ variation s w :=
  Finset.sum_nonneg fun _ _ => abs_nonneg _

/-- Exact reproduction of constants controls the variation by the same mass
precisely when the weights on the active set are nonnegative. -/
theorem variation_eq_mass_iff (s : Finset ι) (w : ι → ℝ) :
    variation s w = ∑ i ∈ s, w i ↔ ∀ i ∈ s, 0 ≤ w i := by
  constructor
  · intro heq i hi
    have h : ∀ j ∈ s, w j ≤ |w j| := fun _ _ => le_abs_self _
    exact abs_eq_self.mp (((Finset.sum_eq_sum_iff_of_le h).mp heq.symm) i hi).symm
  · exact fun hw => Finset.sum_congr rfl (fun i hi => abs_of_nonneg (hw i hi))

theorem eval_sub (s : Finset ι) (w f g : ι → ℝ) :
    eval s w f - eval s w g = eval s w (fun i => f i - g i) := by
  simp only [eval, mul_sub, Finset.sum_sub_distrib]

/-- Spatially varying error estimates are useful for near-singular integrands. -/
theorem abs_eval_le (s : Finset ι) (w f b : ι → ℝ) (hb : ∀ i ∈ s, |f i| ≤ b i) :
    |eval s w f| ≤ ∑ i ∈ s, |w i| * b i := by
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i hi => ?_)
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_left (hb i hi) (abs_nonneg _)

theorem abs_eval_le_variation (s : Finset ι) (w f : ι → ℝ) {ε : ℝ}
    (hf : ∀ i ∈ s, |f i| ≤ ε) : |eval s w f| ≤ variation s w * ε := by
  rw [variation, Finset.sum_mul]
  exact abs_eval_le s w f (fun _ => ε) hf

theorem perturbation (s : Finset ι) (w f g : ι → ℝ) {ε : ℝ}
    (hfg : ∀ i ∈ s, |f i - g i| ≤ ε) :
    |eval s w f - eval s w g| ≤ variation s w * ε := by
  rw [eval_sub]
  exact abs_eval_le_variation _ _ _ hfg

/-- Sharpness for arbitrary data at the indices. If two indices represent one
spatial point, independent nodal data need not interpolate a single function. -/
theorem variation_le_iff (s : Finset ι) (w : ι → ℝ) (C : ℝ) :
    variation s w ≤ C ↔ ∀ f : ι → ℝ, (∀ i ∈ s, |f i| ≤ 1) → |eval s w f| ≤ C := by
  constructor
  · intro h f hf
    exact (abs_eval_le_variation s w f hf).trans (by simpa using h)
  · intro h
    let sign : ι → ℝ := fun i => if 0 ≤ w i then 1 else -1
    have hsign : ∀ i ∈ s, |sign i| ≤ 1 := by
      intro i _
      dsimp [sign]
      split <;> simp
    have hsum : eval s w sign = variation s w := by
      apply Finset.sum_congr rfl
      intro i _
      dsimp [sign]
      split
      · rename_i hp
        rw [mul_one, abs_of_nonneg hp]
      · rename_i hn
        rw [abs_of_neg (lt_of_not_ge hn), mul_neg_one]
    simpa only [hsum, abs_of_nonneg (variation_nonneg s w)] using h sign hsign

/-- The same perturbation bound holds for vector-valued or tensor-valued nodal data. -/
theorem norm_perturbation {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    (s : Finset ι) (w : ι → ℝ) (f g : ι → E) {ε : ℝ}
    (hfg : ∀ i ∈ s, ‖f i - g i‖ ≤ ε) :
    ‖(∑ i ∈ s, w i • f i) - ∑ i ∈ s, w i • g i‖ ≤ variation s w * ε := by
  rw [← Finset.sum_sub_distrib, variation, Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i hi => ?_)
  rw [← smul_sub, norm_smul, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_left (hfg i hi) (abs_nonneg _)

/-- A least-squares quadrature rule can be controlled by **any** comparison
vector satisfying this energy comparison. A minimizer supplies `hcost` as
soon as the comparison vector satisfies the same reproduction constraints. -/
theorem variation_le_of_cost (s : Finset ι) (w v : ι → ℝ)
    (hcost : ∑ i ∈ s, w i ^ 2 ≤ ∑ i ∈ s, v i ^ 2)
    (hv : ∀ i ∈ s, 0 ≤ v i) :
    variation s w ≤ Real.sqrt (s.card : ℝ) * ∑ i ∈ s, v i := by
  apply le_of_sq_le_sq _ (mul_nonneg (Real.sqrt_nonneg _) (Finset.sum_nonneg hv))
  rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg s.card)]
  have h := sq_sum_le_card_mul_sum_sq (s := s) (f := fun i => |w i|)
  simp only [sq_abs] at h
  exact h.trans (mul_le_mul_of_nonneg_left
    (hcost.trans (Finset.sum_sq_le_sq_sum_of_nonneg hv)) (Nat.cast_nonneg _))

/-- Exactness on `p` cancels the reproduced part. The continuous and discrete
remainders can have distinct bounds. The quadrature rule may be signed. -/
theorem error_of_reproduction (s : Finset ι) (w f p : ι → ℝ) {I J B ε : ℝ}
    (hexact : eval s w p = J) (hcontinuous : |I - J| ≤ B)
    (hnodes : ∀ i ∈ s, |f i - p i| ≤ ε) :
    |I - eval s w f| ≤ B + variation s w * ε := by
  refine (abs_sub_le I J (eval s w f)).trans (add_le_add hcontinuous ?_)
  rw [← hexact, abs_sub_comm]
  exact perturbation _ _ _ _ hnodes

/-- If individual remainders scale as `δ ^ r` and total variation scales as
`δ ^ d`, exactness transfers the order `r + d` to the total error. Both
exponents may be real. For uniform estimates choose constants independent of
the horizon and node arrangement under consideration. -/
theorem horizon_error (s : Finset ι) (w f p : ι → ℝ) {I J B C K δ r d : ℝ}
    (hδ : 0 < δ) (hK : 0 ≤ K) (hexact : eval s w p = J)
    (hcontinuous : |I - J| ≤ B * δ ^ (r + d))
    (hnodes : ∀ i ∈ s, |f i - p i| ≤ K * δ ^ r)
    (hvariation : variation s w ≤ C * δ ^ d) :
    |I - eval s w f| ≤ (B + C * K) * δ ^ (r + d) := by
  have hb := error_of_reproduction s w f p hexact hcontinuous hnodes
  exact (hb.trans (add_le_add (le_refl _)
    (mul_le_mul_of_nonneg_right hvariation (mul_nonneg hK (Real.rpow_nonneg hδ.le _))))).trans_eq
      (by rw [Real.rpow_add hδ]; ring)

end NonLocalLib.Kernel.Quadrature
