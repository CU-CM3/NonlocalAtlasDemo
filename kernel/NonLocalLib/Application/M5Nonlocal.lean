module

public import NonLocalLib.Application.M5Propagation
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Group.Integral
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum

@[expose] public section

noncomputable section
open Set MeasureTheory Filter Topology NonLocalLib.Kernel NonLocalLib.Kernel.TimeStep
open scoped ENNReal RealInnerProductSpace

namespace NonLocalLib.Application.M5.Accuracy

/-!
# M5 · A tensor trapezoidal quadrature estimate

The four local bilinear hat weights give a nonnegative partition of
unity, reproduce coordinates and vanish outside the adjacent cells.
Their integrals are the usual area, half-area and quarter-area nodal
weights. We use precisely those properties, so the error estimate also
applies to other partitions with the same accuracy and support.
-/

abbrev Plane := EuclideanSpace ℝ (Fin 2)

variable {ι : Type*} [Fintype ι] {T A M J τ dx dy K : ℝ} {N : ℕ}

/-- Weighted shape functions for the rectangular grid, including the
nodes on the boundary. The measure is area restricted to the body. -/
structure Grid (ι : Type*) [Fintype ι] (dx dy : ℝ) where
  μ : Measure Plane
  finite : IsFiniteMeasure μ
  node : ι → Plane
  hat : ι → Plane → ℝ
  integ : ∀ i, Integrable (hat i) μ
  pos : ∀ᵐ x ∂μ, ∀ i, 0 ≤ hat i x
  total : ∀ᵐ x ∂μ, ∑ i, hat i x = 1
  affine : ∀ᵐ x ∂μ, ∑ i, hat i x • (node i - x) = 0
  support : ∀ᵐ x ∂μ, ∀ i, hat i x ≠ 0 → ‖node i - x‖^2 ≤ dx^2 + dy^2

/-- A Lipschitz derivative on the integration region and all segments
to active nodes suffices. We use an extension to the ambient plane. -/
structure Regular (f : Plane → ℝ) (M : ℝ) where
  D : Plane → Plane →L[ℝ] ℝ
  smooth : ∀ x, HasFDerivAt f (D x) x
  lip : ∀ x y, ‖D x - D y‖ ≤ M*‖x-y‖

namespace Regular

theorem remainder {f : Plane → ℝ} (r : Regular f M) (mp : 0 ≤ M) (x y : Plane) :
    |f y - f x - r.D x (y-x)| ≤ M*‖y-x‖^2 := by
  let g (z : Plane) := f z - r.D x z
  let B := Metric.closedBall x ‖y-x‖
  have d (z : Plane) (_ : z ∈ B) : HasFDerivWithinAt g (r.D z - r.D x) B z :=
    ((r.smooth z).sub (r.D x).hasFDerivAt).hasFDerivWithinAt
  have b (z : Plane) (hz : z ∈ B) : ‖r.D z - r.D x‖ ≤ M*‖y-x‖ :=
    (r.lip z x).trans (mul_le_mul_of_nonneg_left
      (by simpa only [B,Metric.mem_closedBall,dist_eq_norm] using hz) mp)
  have e := (convex_closedBall x ‖y-x‖).norm_image_sub_le_of_norm_hasFDerivWithin_le d b
    (Metric.mem_closedBall_self (norm_nonneg _)) (by simp [B,dist_eq_norm] : y ∈ B)
  unfold g at e
  rw [Real.norm_eq_abs,sub_sub_sub_comm,← map_sub,mul_assoc,← sq] at e
  exact e

end Regular

namespace Grid

variable (G : Grid ι dx dy)

def area := G.μ.real univ
def weight (i : ι) := ∫ x, G.hat i x ∂G.μ
def interpolate (f : Plane → ℝ) (x : Plane) := ∑ i, G.hat i x * f (G.node i)

theorem area_pos : 0 ≤ G.area := measureReal_nonneg
theorem nonnegative (i : ι) : 0 ≤ G.weight i :=
  integral_nonneg_of_ae (G.pos.mono fun _ hx => hx i)

theorem total_weight : ∑ i, G.weight i = G.area := by
  let _ := G.finite
  unfold weight area
  rw [← integral_finsetSum _ (fun i _ => G.integ i),integral_congr_ae G.total,integral_const]
  simp

theorem interpolate_i (f : Plane → ℝ) : Integrable (G.interpolate f) G.μ :=
  integrable_finsetSum _ fun i _ => (G.integ i).mul_const _

theorem interpolate_eq (f : Plane → ℝ) :
    (∫ x, G.interpolate f x ∂G.μ) = ∑ i, G.weight i * f (G.node i) := by
  unfold interpolate weight
  rw [integral_finsetSum _ (fun i _ => (G.integ i).mul_const _)]
  simp_rw [integral_mul_const]

theorem pointwise (mp : 0 ≤ M) {f : Plane → ℝ} (r : Regular f M) :
    ∀ᵐ x ∂G.μ, |G.interpolate f x - f x| ≤ M*(dx^2+dy^2) := by
  filter_upwards [G.pos,G.total,G.affine,G.support] with x p q a s
  have t : ∑ i, G.hat i x * r.D x (G.node i - x) = 0 := by
    have h := congrArg (r.D x) a
    simpa only [map_sum,map_smul,smul_eq_mul,map_zero] using h
  have e : G.interpolate f x - f x =
      ∑ i, G.hat i x * (f (G.node i) - f x - r.D x (G.node i-x)) := by
    simp only [interpolate,mul_sub,Finset.sum_sub_distrib,t,sub_zero,← Finset.sum_mul,q,one_mul]
  rw [e]
  have j (i : ι) : |G.hat i x * (f (G.node i) - f x - r.D x (G.node i-x))| ≤
      G.hat i x * (M*(dx^2+dy^2)) := by
    by_cases h : G.hat i x = 0
    · simp [h]
    rw [abs_mul,abs_of_nonneg (p i)]
    exact mul_le_mul_of_nonneg_left ((r.remainder mp x (G.node i)).trans
      (mul_le_mul_of_nonneg_left (s i h) mp)) (p i)
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun i _ => j i).trans_eq ?_)
  rw [← Finset.sum_mul,q,one_mul]

theorem quadrature (mp : 0 ≤ M) {f : Plane → ℝ} (r : Regular f M) (hi : Integrable f G.μ) :
    |(∫ x, f x ∂G.μ) - ∑ i, G.weight i * f (G.node i)| ≤ G.area*M*(dx^2+dy^2) := by
  let _ := G.finite
  rw [abs_sub_comm,← G.interpolate_eq,← integral_sub (G.interpolate_i f) hi,← Real.norm_eq_abs]
  have h : ∀ᵐ x ∂G.μ, ‖G.interpolate f x - f x‖ ≤ M*(dx^2+dy^2) := by
    simp only [Real.norm_eq_abs]
    exact G.pointwise mp r
  refine (norm_integral_le_of_norm_le (integrable_const _) h).trans_eq ?_
  rw [integral_const,smul_eq_mul,area,mul_assoc]

def matrix (k : Plane → ℝ) (i j : ι) := G.weight j * k (G.node j - G.node i)

theorem variation (k : Plane → ℝ) (bound : ∀ i j, |k (G.node j - G.node i)| ≤ K) (i : ι) :
    Quadrature.variation Finset.univ (G.matrix k i) ≤ G.area*K := by
  unfold Quadrature.variation matrix
  refine (Finset.sum_le_sum (g := fun j => G.weight j * K) ?_).trans_eq ?_
  · intro j _
    rw [abs_mul,abs_of_nonneg (G.nonnegative j)]
    exact mul_le_mul_of_nonneg_left (bound i j) (G.nonnegative j)
  rw [← Finset.sum_mul,G.total_weight]

def integrand (k : Plane → ℝ) (u : Plane → ℝ) (i : ι) (x : Plane) :=
  k (x-G.node i) * (u x - u (G.node i))

/-- Spatial regularity is required for the product actually integrated.
In particular, continuity of the bare kernel alone is not used as a
substitute for a second-order quadrature hypothesis. -/
structure Solution (G : Grid ι dx dy) (w : Path ι T A) (N : ℕ) (τ M K : ℝ) where
  k : Plane → ℝ
  hk : ∀ i j, |k (G.node j - G.node i)| ≤ K
  u : ℕ → Plane → ℝ
  trace : ∀ n < N, ∀ i, u n (G.node i) = w.sample τ n i
  law : ∀ n < N, ∀ i, w.rhs τ n i = ∫ x, G.integrand k (u n) i x ∂G.μ
  finite : ∀ n < N, ∀ i, Integrable (G.integrand k (u n) i) G.μ
  regular : ∀ n < N, ∀ i, Regular (G.integrand k (u n) i) M

-- claim: M5-t2-5@2
/-- Corrected Theorem 2.5. The bound is uniform over nodes and times.
Only the body area, regularity and pointwise kernel bounds enter the
constant. The time and space widths have no relative restriction. -/
theorem trapezoidal (w : Path ι T A) (h : G.Solution w N τ M K)
    (hp : 0 < τ) (mp : 0 ≤ M) (kp : 0 ≤ K) (finish : atStep τ N ≤ T)
    (u : ℕ → ι → ℝ) (init : u 0 = w.sample τ 0)
    (steps : ∀ n < N, Step (spatial (G.matrix h.k) τ) τ (u n) (u (n+1)) 0) :
    (∀ n ≤ N, ∀ i, |u n i - w.sample τ n i| ≤
      Path.envelope T A (2*(G.area*K)) (G.area*M) (τ,dx,dy)) ∧
    Tendsto (Path.envelope T A (2*(G.area*K)) (G.area*M)) (𝓝 (0,0,0)) (𝓝 0) := by
  have gp := G.area_pos
  refine ⟨w.estimate (D := FiniteDiffusion.diffusion (G.matrix h.k)) hp finish
    (by positivity) (by positivity) ?_ ?_ (fun _ _ => rfl) ?_ u init steps, Path.vanishes _ _ _ _⟩
  · rw [show τ*(2*(G.area*K)) = 2*τ*(G.area*K) by ring]
    exact spatial_growth hp.le (G.variation h.k h.hk)
  · intro i
    simp [FiniteDiffusion.diffusion]
  intro n hn i
  have e := G.quadrature mp (h.regular n hn i) (h.finite n hn i)
  rw [h.law n hn i]
  simpa only [integrand,h.trace n hn,FiniteDiffusion.diffusion,matrix,mul_assoc] using e

#print axioms trapezoidal

end Grid

end NonLocalLib.Application.M5.Accuracy

end
