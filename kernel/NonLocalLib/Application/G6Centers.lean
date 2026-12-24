module

public import NonLocalLib.Kernel.ClusterCost
import Mathlib.Tactic.Linarith

/-!
# G6 · Stability of the minimum clustering cost

Use the coupling characterization behind (2.16) of the 2015 manuscript.
Allow arbitrary nonempty finite index types for the centers. Costs use
the squared distance to the nearest center.
-/

public section
namespace NonLocalLib.Application.G6Centers
open MeasureTheory Filter Topology NonLocalLib.Kernel.ClusterCost

variable {E I : Type*} [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E]
    [Fintype I] [Nonempty I]

-- claim: G6-t1-8@1
/-- Theorem 1.8, minimum values and optimality of all cluster points.
Given couplings whose root mean square transport distance tends to zero
and attained k-means minima, prove convergence of the squared costs.
Every convergent subsequence of optimal configurations has an optimal
limit. Existence of optimal configurations and their precompactness are
not derived in this step. -/
theorem stability (μ : ℕ → Measure E) (ν : Measure E)
    (π : ℕ → Measure (E × E)) [∀ n, IsProbabilityMeasure (π n)]
    (mx : ∀ n, MeasurePreserving Prod.fst (π n) (μ n))
    (my : ∀ n, MeasurePreserving Prod.snd (π n) ν)
    (hx : ∀ n, MemLp Prod.fst 2 (π n)) (hy : ∀ n, MemLp Prod.snd 2 (π n))
    (small : Tendsto (fun n => ‖((hx n).sub (hy n)).toLp _‖) atTop (𝓝 0))
    (z : ℕ → I → E) (w : I → E)
    (hz : ∀ n (b : I → E), cost (μ n) (z n) ≤ cost (μ n) b)
    (hw : ∀ b : I → E, cost ν w ≤ cost ν b) :
    Tendsto (fun n => cost (μ n) (z n)) atTop (𝓝 (cost ν w)) ∧
      ∀ (φ : ℕ → ℕ), StrictMono φ → ∀ v, Tendsto (z ∘ φ) atTop (𝓝 v) →
        ∀ b : I → E, cost ν v ≤ cost ν b := by
  let d := fun n => ‖((hx n).sub (hy n)).toLp _‖
  let r := fun n => Real.sqrt (cost (μ n) (z n))
  let m := Real.sqrt (cost ν w)
  have close (n : ℕ) (b : I → E) :
      |Real.sqrt (cost (μ n) b) - Real.sqrt (cost ν b)| ≤ d n := by
    simpa only [dist_self, add_zero] using perturb (hx n) (hy n) (mx n) (my n) b b
  have bound (n : ℕ) : dist (r n) m ≤ d n := by
    rw [Real.dist_eq, abs_le]
    have h := abs_le.mp (close n (z n))
    have h' := abs_le.mp (close n w)
    unfold r m
    constructor
    · linarith only [h.1,Real.sqrt_le_sqrt (hw (z n))]
    · linarith only [h'.2,Real.sqrt_le_sqrt (hz n w)]
  have lim : Tendsto r atTop (𝓝 m) := tendsto_iff_dist_tendsto_zero.mpr
    (tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds small
      (fun _ => dist_nonneg) bound)
  have nonneg (η : Measure E) (b : I → E) : 0 ≤ cost η b :=
    integral_nonneg fun _ => sq_nonneg _
  constructor
  · simpa only [r, m, Real.sq_sqrt (nonneg _ _)] using lim.pow 2
  intro φ hφ v hv b
  have lim' : Tendsto (r ∘ φ) atTop (𝓝 (Real.sqrt (cost ν v))) := by
    have h := (small.comp hφ.tendsto_atTop).add (tendsto_iff_dist_tendsto_zero.mp hv)
    rw [zero_add] at h
    apply tendsto_iff_dist_tendsto_zero.mpr
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h
      (fun _ => dist_nonneg) fun n => ?_
    rw [Real.dist_eq]
    exact perturb (hx _) (hy _) (mx _) (my _) (z (φ n)) v
  have h := tendsto_nhds_unique lim' (lim.comp hφ.tendsto_atTop)
  have ht : cost ν v = cost ν w := by
    rw [← Real.sq_sqrt (nonneg ν v), ← Real.sq_sqrt (nonneg ν w), h]
  exact ht.trans_le (hw b)

#print axioms stability

end NonLocalLib.Application.G6Centers
