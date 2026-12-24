module

public import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# G7 · Local graph consistency

Calder, arXiv:1711.10144v4, PDF pp. 6, 13–15 and 24–25, (12), (35)–(36)
and (44). The first estimate is deterministic and simultaneous
over the coefficients of every allowed test function.
-/

public section
namespace NonLocalLib.Application.G7Consistency
open Filter Topology Real Set

-- claim: G7-t5@1
/-- Convert bounds on the normalized errors in all first and
second moments into a single error bound on the expansion in (36).
The remainder R absorbs the third order Taylor error, with h ≤ δ.
The estimates on the random moments and degree are inputs here. -/
theorem moment_error {I : Type*} [Fintype I]
    {p m : I → ℝ} {a M : I → I → ℝ}
    {L H h β δ K R : ℝ} (hh : h ≤ δ)
    (hk : 0 ≤ K) (hb : 0 ≤ β) (_hd : 0 ≤ δ)
    (hp : ∀ i, |p i| ≤ β) (ha : ∀ i j, |a i j| ≤ β)
    (hm : ∀ i, |m i| ≤ K*δ) (hM : ∀ i j, |M i j| ≤ K*δ)
    (hr : |R| ≤ K*β*h)
    (hexp : L-H = (∑ i, p i * m i) + (∑ i, ∑ j, a i j * M i j)/2 + R) :
    |L-H| ≤ ((Fintype.card I:ℝ) + (Fintype.card I:ℝ)^2/2 + 1) * K * β * δ := by
  have b {x y : ℝ} (hx : |x| ≤ β) (hy : |y| ≤ K*δ) : |x*y| ≤ β*(K*δ) := by
    rw [abs_mul]
    exact mul_le_mul hx hy (abs_nonneg _) hb
  have f : |∑ i, p i * m i| ≤ (Fintype.card I:ℝ) * (β*(K*δ)) := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    simpa using (Finset.sum_le_sum (s := Finset.univ)
      (fun i _ => b (hp i) (hm i)))
  have g : |∑ i, ∑ j, a i j * M i j| ≤
      (Fintype.card I:ℝ) * ((Fintype.card I:ℝ) * (β*(K*δ))) := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    have r (i : I) : |∑ j, a i j * M i j| ≤ (Fintype.card I:ℝ) * (β*(K*δ)) := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      simpa using (Finset.sum_le_sum (s := Finset.univ)
        (fun j _ => b (ha i j) (hM i j)))
    simpa using (Finset.sum_le_sum (s := Finset.univ) (fun i _ => r i))
  rw [hexp]
  refine (abs_add_le _ _).trans ((add_le_add_left (abs_add_le _ _) _).trans ?_)
  rw [abs_div, abs_of_pos (by norm_num : (0:ℝ) < 2)]
  linarith [mul_le_mul_of_nonneg_left hh (mul_nonneg hk hb)]

#print axioms moment_error

/-- A bounded perturbation cannot keep the optimizer away from
the quadratic peak (12) as the coefficient of s Φ(s) diverges. -/
theorem peak {Φ : ℝ → ℝ} {s₀ θ K : ℝ} {a r : ℕ → ℝ}
    (ht : 0 < θ) (ha : Tendsto a atTop atTop)
    (gap : ∀ s ∈ Icc (0:ℝ) 2, s*Φ s + θ*(s-s₀)^2 ≤ s₀*Φ s₀)
    (hr : ∀ n, r n ∈ Icc (0:ℝ) 2)
    (h : ∀ n, a n * (s₀*Φ s₀) ≤ a n * (r n * Φ (r n)) + K) :
    Tendsto r atTop (𝓝 s₀) := by
  refine Metric.tendsto_nhds.mpr fun ε he => ?_
  filter_upwards [ha.eventually (eventually_gt_atTop (K/(θ*ε^2))),
    ha.eventually (eventually_gt_atTop 0)] with n hn hp
  rw [Real.dist_eq]
  by_contra! hg
  have ht' : ε^2 ≤ (r n-s₀)^2 := by nlinarith [sq_abs (r n-s₀)]
  have hx := (div_lt_iff₀ (show 0 < θ*ε^2 by positivity)).mp hn
  have hy := mul_le_mul_of_nonneg_left (gap _ (hr n)) hp.le
  linarith [h n, mul_le_mul_of_nonneg_left ht' (mul_nonneg hp.le ht.le)]

-- claim: G7-t6@1
/-- Recover the coefficient in (44) from the two opposite radial
maximizations on p. 15. Let a = |∇φ|/h, d = Δ∞φ and z = Hₙφ/h².
Assume the Taylor reduction, convergent d, divergent a and uniform
bounds on the second-order perturbations. Both optimizing radii
and the full radial difference are handled in this argument. -/
theorem radial_limit {Φ : ℝ → ℝ} {s₀ θ K D : ℝ} {a d r t z e : ℕ → ℝ}
    (hs : s₀ ∈ Icc (0:ℝ) 2) (ht : 0 < θ)
    (hf : ContinuousAt Φ s₀) (ha : Tendsto a atTop atTop)
    (hd : Tendsto d atTop (𝓝 D)) (he : Tendsto e atTop (𝓝 0))
    (gap : ∀ s ∈ Icc (0:ℝ) 2, s*Φ s + θ*(s-s₀)^2 ≤ s₀*Φ s₀)
    (hr : ∀ n, r n ∈ Icc (0:ℝ) 2) (hu : ∀ n, t n ∈ Icc (0:ℝ) 2) :
    let P := fun n s => a n * (s*Φ s)
    let Q := fun n s => s^2 * Φ s * d n / 2
    (∀ n s, s ∈ Icc (0:ℝ) 2 → |Q n s| ≤ K) →
    (∀ n s, s ∈ Icc (0:ℝ) 2 → P n s + Q n s ≤ P n (r n) + Q n (r n)) →
    (∀ n s, s ∈ Icc (0:ℝ) 2 → P n s - Q n s ≤ P n (t n) - Q n (t n)) →
    (∀ n, z n = P n (r n) + Q n (r n) - (P n (t n) - Q n (t n)) + e n) →
    Tendsto z atTop (𝓝 (s₀^2 * Φ s₀ * D)) := by
  intro P Q hb hmax hmin h
  have h1 := peak (K := 2*K) ht ha gap hr (by
    intro n
    change P n s₀ ≤ P n (r n) + 2*K
    linarith [hmax n _ hs, (abs_le.mp (hb n _ hs)).1, (abs_le.mp (hb n _ (hr n))).2])
  have h2 := peak (K := 2*K) ht ha gap hu (by
    intro n
    change P n s₀ ≤ P n (t n) + 2*K
    linarith [hmin n _ hs, (abs_le.mp (hb n _ hs)).2, (abs_le.mp (hb n _ (hu n))).1])
  have f {w : ℕ → ℝ} (hw : Tendsto w atTop (𝓝 s₀)) :
      Tendsto (fun n => (w n)^2 * Φ (w n) * d n + e n) atTop (𝓝 (s₀^2 * Φ s₀ * D)) := by
    simpa using ((((hw.pow 2).mul (hf.tendsto.comp hw)).mul hd).add he)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le (f h2) (f h1) ?_ ?_
  · intro n
    have hm := hmax n _ (hu n)
    rw [h n]
    unfold Q at *
    linarith
  · intro n
    have hm := hmin n _ (hr n)
    rw [h n]
    unfold Q at *
    linarith

#print axioms radial_limit

open MeasureTheory

-- claim: G7-t7@1
/-- Remove the weak test cutoff of p. 25 and prove the upper
comparison with the zero-source weak solution v. Apply the result
to the negatives for the reverse comparison. G is the weighted
p-power gradient error, assumed zero on coincidence sets. The
truncated weak estimates, comparison at positive load, existence
and the anchored Morrey estimate are inputs. -/
theorem remove_cutoff {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {u v : X → ℝ} {U G : ℕ → X → ℝ} {C K p : ℝ} {ε : ℕ → ℝ}
    (hp : 0 < p) (hC : 0 ≤ C)
    (he : Tendsto ε atTop (𝓝 0)) (hcomp : ∀ n x, u x ≤ U n x)
    (hg : ∀ n, Integrable (G n) μ)
    (hzero : ∀ n, ∀ᵐ x ∂μ, U n x = v x → G n x = 0)
    (hm : ∀ n δ, MeasurableSet {x | δ < |U n x-v x|})
    (hcut : ∀ n δ, 0 < δ → (∫ x in {x | δ < |U n x-v x|}, G n x ∂μ) ≤ K*ε n)
    (hmor : ∀ n x, |U n x-v x|^p ≤ C * ∫ y, G n y ∂μ) :
    ∀ x, u x ≤ v x := by
  have bound (n : ℕ) : (∫ x, G n x ∂μ) ≤ K*ε n := by
    let d := fun i : ℕ => 1/((i:ℝ)+1)
    let S := fun i => {x | d i < |U n x-v x|}
    have hd : Tendsto d atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
    have t : Tendsto (fun i => ∫ x, (S i).indicator (G n) x ∂μ)
        atTop (𝓝 (∫ x, G n x ∂μ)) := by
      refine tendsto_integral_of_dominated_convergence (fun x => ‖G n x‖)
        (fun i => (hg n).aestronglyMeasurable.indicator (hm n (d i))) (hg n).norm
        (fun i => Eventually.of_forall fun x => norm_indicator_le_norm_self _ _) ?_
      filter_upwards [hzero n] with x hx
      by_cases heq : U n x = v x
      · have hz := hx heq
        simp [indicator, hz]
      · have hpos := abs_pos.mpr (sub_ne_zero.mpr heq)
        apply tendsto_const_nhds.congr'
        filter_upwards [hd.eventually (gt_mem_nhds hpos)] with i hi
        exact (indicator_of_mem (show x ∈ S i from hi) _).symm
    refine le_of_tendsto t (Eventually.of_forall fun i => ?_)
    rw [integral_indicator (hm n (d i))]
    exact hcut n (d i) (by unfold d; positivity)
  intro x
  by_contra! hx
  have ht := he.const_mul (C*K)
  rw [mul_zero] at ht
  have h : (u x-v x)^p ≤ 0 := by
    apply ge_of_tendsto ht
    refine Eventually.of_forall fun n => ?_
    have hd : u x-v x ≤ |U n x-v x| :=
      (sub_le_sub_right (hcomp n x) _).trans (le_abs_self _)
    rw [mul_assoc]
    exact (rpow_le_rpow (sub_pos.mpr hx).le hd hp.le).trans
      ((hmor n x).trans (mul_le_mul_of_nonneg_left (bound n) hC))
  exact (rpow_pos_of_pos (sub_pos.mpr hx) p).not_ge h

#print axioms remove_cutoff

end NonLocalLib.Application.G7Consistency
