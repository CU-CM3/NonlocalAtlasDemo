module

public import NonLocalLib.Application.S13Energy
public import NonLocalLib.Kernel.LinearEvolution
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# S13 · From periodic quadrature and the ETD integrals to the invariant box

Each mesh displacement acts by a permutation. Its inverse represents the
opposite displacement. Periodic wrapping may map multiple displacements
to one node. Their weights are added, without assuming different neighbors.
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.S13Grid
open NonLocalLib.Kernel NonLocalLib.Kernel.LinearEvolution NonLocalLib.Kernel.FiniteDiffusion
  NonLocalLib.Kernel.DoubleWell S13 Set MeasureTheory

section Quadrature

variable {d : ℕ}

def oneNorm (s : Fin d → ℝ) := ∑ i, |s i|
def sqNorm (s : Fin d → ℝ) := ∑ i, (s i) ^ 2

/-- Tensor products of the one-dimensional piecewise linear hats. -/
def hat (h y s : Fin d → ℝ) := ∏ i, max 0 (1 - |s i - y i| / h i)

/-- Coefficient of one centered difference, including ε² from (2.5).
The measure is Lebesgue measure on the horizon ball. -/
def coefficient (ε δ : ℝ) (ρ : ℝ → ℝ) (h y : Fin d → ℝ) :=
  ε ^ 2 * oneNorm y / sqNorm y * ((1 / 2 : ℝ) *
    ∫ s in {z : Fin d → ℝ | Real.sqrt (sqNorm z) < δ},
      hat h y s * (sqNorm s / oneNorm s) * ρ (Real.sqrt (sqNorm s)))

theorem nonneg (ε δ : ℝ) (ρ : ℝ → ℝ) (hρ : ∀ r, 0 ≤ r → 0 ≤ ρ r)
    (h y : Fin d → ℝ) : 0 ≤ coefficient ε δ ρ h y := by
  have h1 (z : Fin d → ℝ) : 0 ≤ oneNorm z := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have h2 (z : Fin d → ℝ) : 0 ≤ sqNorm z := Finset.sum_nonneg fun _ _ => sq_nonneg _
  refine mul_nonneg (div_nonneg (mul_nonneg (sq_nonneg _) (h1 _)) (h2 _))
    (mul_nonneg (by norm_num) (integral_nonneg ?_))
  intro s
  exact mul_nonneg (mul_nonneg (Finset.prod_nonneg fun _ _ => le_max_left _ _)
    (div_nonneg (h2 _) (h1 _))) (hρ _ (Real.sqrt_nonneg _))

end Quadrature

variable {ι σ : Type*} [Fintype ι] [Fintype σ] [DecidableEq ι]

def weights (move : σ → Equiv.Perm ι) (c : σ → ℝ) (i j : ι) : ℝ :=
  ∑ k, ((if move k i = j then c k else 0) +
         (if (move k).symm i = j then c k else 0))

omit [Fintype ι] in
theorem weights_nonneg (move : σ → Equiv.Perm ι) {c : σ → ℝ}
    (hc : ∀ k, 0 ≤ c k) (i j : ι) : 0 ≤ weights move c i j := by
  apply Finset.sum_nonneg
  exact fun k _ => add_nonneg (ite_nonneg (hc k) le_rfl) (ite_nonneg (hc k) le_rfl)

omit [Fintype ι] in
theorem weights_symm (move : σ → Equiv.Perm ι) (c : σ → ℝ) (i j : ι) :
    weights move c i j = weights move c j i := by
  apply Finset.sum_congr rfl
  intro k _
  have inv (a b : ι) : (move k).symm a = b ↔ move k b = a := by
    constructor
    · intro e
      rw [← e]
      exact (move k).apply_symm_apply _
    · intro e
      rw [← e]
      exact (move k).symm_apply_apply _
  simp only [inv]
  rw [add_comm]

/-- Equation (2.2) including all periodic coincidences. -/
theorem stencil (move : σ → Equiv.Perm ι) (c : σ → ℝ) (x : ι → ℝ) (i : ι) :
    diffusion (weights move c) x i =
      ∑ k, c k * (x (move k i) + x ((move k).symm i) - 2 * x i) := by
  simp only [diffusion, weights, Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro k _
  simp [add_mul, ite_mul, Finset.sum_add_distrib]
  ring

section Time
omit [Fintype σ] [DecidableEq ι]

def minusDiff (w : ι → ι → ℝ) : (ι → ℝ) →ₗ[ℝ] (ι → ℝ) where
  toFun u i := -diffusion w u i
  map_add' u v := by
    ext i
    simp only [diffusion, Pi.add_apply, ← neg_add, ← Finset.sum_add_distrib]
    congr 1
    apply Finset.sum_congr rfl
    intro j _
    ring
  map_smul' r u := by
    ext i
    simp only [diffusion, RingHom.id_apply, Pi.smul_apply, smul_eq_mul,
      mul_neg, Finset.mul_sum]
    congr 1
    apply Finset.sum_congr rfl
    intro j _
    ring

/-- Minus the stabilized operator (2.6). -/
def generator (w : ι → ι → ℝ) (κ : ℝ) : (ι → ℝ) →L[ℝ] (ι → ℝ) :=
  (-(minusDiff w) - κ • LinearMap.id).toContinuousLinearMap

theorem generator_apply (w : ι → ι → ℝ) (κ : ℝ) (u : ι → ℝ) (i : ι) :
    generator w κ u i = diffusion w u i - κ * u i := by
  change -(-diffusion w u i) - κ * u i = _
  rw [neg_neg]

/-- The exponential integrals of (2.9), (2.11), with the indicated load. -/
def advance (w : ι → ι → ℝ) (κ τ : ℝ) (x : ι → ℝ) (b : ℝ → ι → ℝ) :=
  prop (generator w κ) τ x +
    ∫ s in (0 : ℝ)..τ, prop (generator w κ) (τ - s) (b s)

theorem to_stage (w : ι → ι → ℝ) (κ : ℝ) {τ : ℝ} (hτ : 0 ≤ τ)
    (x : ι → ℝ) (b : ℝ → ι → ℝ) (hb : Continuous b) :
    Stage w κ τ x (advance w κ τ x b) (fun i t => b t i) := by
  let A := generator w κ
  let u := response A b x
  have hd (t : ℝ) : HasDerivAt u (A (u t) + b t) t := response_deriv A hb x t
  have hu : Continuous u := continuous_iff_continuousAt.mpr fun t => (hd t).continuousAt
  refine ⟨fun i t => u t i, fun i => ((continuous_apply i).comp hu).continuousOn,
    fun i => congrFun (response_initial A b x) i,
    fun i => congrFun (duhamel A (hb.continuousOn (s := Icc 0 τ)) x ⟨hτ, le_rfl⟩) i, ?_⟩
  intro i t _
  let e : (ι → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj i
  have h := e.hasFDerivAt.comp_hasDerivAt t (hd t)
  change HasDerivAt (fun t => u t i) (generator w κ (u t) i + b t i) t at h
  rw [generator_apply] at h
  exact h

def etdOne (w : ι → ι → ℝ) (κ τ : ℝ) (x : ι → ℝ) :=
  advance w κ τ x (fun _ => reaction κ ∘ x)

def etdTwo (w : ι → ι → ℝ) (κ τ : ℝ) (x : ι → ℝ) :=
  let p := etdOne w κ τ x
  advance w κ τ x (fun t i =>
    (1 - t / τ) * reaction κ (x i) + (t / τ) * reaction κ (p i))

theorem first (w : ι → ι → ℝ) (κ : ℝ) {τ : ℝ} (hτ : 0 < τ) (x : ι → ℝ) :
    First w κ τ x (etdOne w κ τ x) :=
  to_stage w κ hτ.le x (fun _ => reaction κ ∘ x) continuous_const

theorem second (w : ι → ι → ℝ) (κ : ℝ) {τ : ℝ} (hτ : 0 < τ) (x : ι → ℝ) :
    Second w κ τ x (etdTwo w κ τ x) := by
  let p := etdOne w κ τ x
  refine ⟨p, first w κ hτ x, to_stage w κ hτ.le x
    (fun t i => (1 - t / τ) * reaction κ (x i) + (t / τ) * reaction κ (p i)) ?_⟩
  apply continuous_pi
  intro i
  have h : Continuous (fun t : ℝ => t / τ) := continuous_id.div_const _
  exact ((continuous_const.sub h).mul continuous_const).add (h.mul continuous_const)

end Time

variable {d : ℕ}

/-- General periodic grid with a finite list of mesh displacements y.
The maps move correspond to i ↦ i + j on the periodic grid. -/
def grid (move : σ → Equiv.Perm ι) (ε δ : ℝ) (ρ : ℝ → ℝ) (h : Fin d → ℝ) (y : σ → Fin d → ℝ) :=
  weights move (fun k => coefficient ε δ ρ h (y k))

-- claim: S13-result-1@2
/-- Theorems 3.4–3.5. For the sampled initial vector in the unit box
and every positive time step, the updates (2.9) and (2.11) preserve it.
Using L∞ here requires a representative bounded at the sampling nodes. -/
theorem discrete_box (move : σ → Equiv.Perm ι) (ε δ : ℝ)
    (ρ : ℝ → ℝ) (hρ : ∀ r, 0 ≤ r → 0 ≤ ρ r) (h : Fin d → ℝ) (y : σ → Fin d → ℝ)
    {κ τ : ℝ} (hκ : 2 ≤ κ) (hτ : 0 < τ)
    (u : ℕ → ι → ℝ) (init : ∀ i, |u 0 i| ≤ 1)
    (steps : ∀ n, u (n+1) = etdOne (grid move ε δ ρ h y) κ τ (u n) ∨
      u (n+1) = etdTwo (grid move ε δ ρ h y) κ τ (u n)) :
    ∀ n i, |u n i| ≤ 1 := by
  refine maximumBound (weights_nonneg move (fun k => nonneg ε δ ρ hρ h (y k))) hκ hτ u init ?_
  intro n
  rcases steps n with e | e
  · rw [e]
    exact Or.inl (first _ _ hτ _)
  · rw [e]
    exact Or.inr (second _ _ hτ _)
#print axioms discrete_box

section Energy
omit [Fintype σ] [DecidableEq ι]

theorem generator_symmetric {w : ι → ι → ℝ} (hw : ∀ i j, w i j = w j i)
    (κ : ℝ) (u v : ι → ℝ) : dot (generator w κ u) v = dot (generator w κ v) u := by
  have he : (∑ i, ∑ j, w i j * u j * v i) = ∑ i, ∑ j, w i j * v j * u i := by
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    rw [hw j i]
    ring
  have symm (x y : ι → ℝ) :
      dot (generator w κ x) y =
        (∑ i, ∑ j, w i j * x j * y i) - ∑ i, ((∑ j, w i j) + κ) * x i * y i := by
    unfold dot
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro i _
    simp only [generator_apply, diffusion, mul_sub, Finset.sum_sub_distrib,
      ← Finset.sum_mul]
    ring
  rw [symm, symm v u, he]
  congr 1
  exact Finset.sum_congr rfl (fun i _ => mul_right_comm _ _ _)

theorem dot_deriv {u v : ℝ → ι → ℝ} {a b : ι → ℝ} {t : ℝ}
    (hu : HasDerivAt u a t) (hv : HasDerivAt v b t) :
    HasDerivAt (fun s => dot (u s) (v s)) (dot a (v t) + dot (u t) b) t := by
  unfold dot
  rw [← Finset.sum_add_distrib]
  refine HasDerivAt.fun_sum (A := fun i s => u s i * v s i) ?_
  intro i _
  let e : (ι → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj i
  exact (e.hasFDerivAt.comp_hasDerivAt t hu).mul (e.hasFDerivAt.comp_hasDerivAt t hv)

/-- The frozen-load quadratic along the exact first-order stage. -/
def quadratic (A : (ι → ℝ) →L[ℝ] (ι → ℝ)) (b z : ι → ℝ) :=
  -dot (A z) z / 2 - dot b z

theorem dissipate (A : (ι → ℝ) →L[ℝ] (ι → ℝ)) (hA : ∀ v w, dot (A v) w = dot (A w) v)
    (b x : ι → ℝ) {τ : ℝ} (hτ : 0 ≤ τ) :
    quadratic A b (response A (fun _ => b) x τ) ≤ quadratic A b x := by
  let z := response A (fun _ => b) x
  let v := fun t => A (z t) + b
  let F := fun t => quadratic A b (z t)
  have hd (t : ℝ) : HasDerivAt F (-dot (v t) (v t)) t := by
    have hz : HasDerivAt z (v t) t := response_deriv A continuous_const x t
    have h := ((dot_deriv (A.hasFDerivAt.comp_hasDerivAt t hz) hz).neg.div_const
      (2 : ℝ)).sub (dot_deriv (hasDerivAt_const t b) hz)
    have sum : dot (v t) (v t) = dot (A (z t)) (v t) + dot b (v t) := by
      change dot (A (z t) + b) _ = _
      simp only [dot, Pi.add_apply, add_mul, Finset.sum_add_distrib]
    rw [sum]
    have hz0 : dot 0 (z t) = 0 := by simp [dot]
    rw [Function.comp_apply, hA (v t) (z t), hz0] at h
    convert h using 1
    · rfl
    · ring
  have ant : AntitoneOn F (Icc 0 τ) := by
    apply antitoneOn_of_deriv_nonpos (convex_Icc _ _)
    · exact (continuous_iff_continuousAt.mpr (fun t => (hd t).continuousAt)).continuousOn
    · exact fun t _ => (hd t).differentiableAt.differentiableWithinAt
    · intro t _
      rw [(hd t).deriv]
      exact neg_nonpos.mpr (Finset.sum_nonneg fun i _ => mul_self_nonneg (v t i))
  have h := ant (left_mem_Icc.mpr hτ) (right_mem_Icc.mpr hτ) hτ
  simpa only [F, z, response_initial] using h

theorem compare_quadratic (w : ι → ι → ℝ) {κ : ℝ} (hκ : 2 ≤ κ)
    (x y : ι → ℝ) (hx : ∀ i, |x i| ≤ 1) (hy : ∀ i, |y i| ≤ 1) :
    energy (minusDiff w) y - energy (minusDiff w) x ≤
      quadratic (generator w κ) (reaction κ ∘ x) y -
        quadratic (generator w κ) (reaction κ ∘ x) x := by
  simp only [energy, quadratic, dot, ← Finset.sum_neg_distrib, Finset.sum_div,
    ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  apply Finset.sum_le_sum
  intro i _
  have h := mul_nonneg (sub_nonneg.mpr ((threshold_le (hx i) (hy i)).trans
    (by linarith : (1 : ℝ) ≤ κ / 2))) (sq_nonneg (y i - x i))
  have hL (z : ι → ℝ) : minusDiff w z i = -diffusion w z i := rfl
  rw [hL, hL, generator_apply, generator_apply, Function.comp_apply, reaction]
  linarith only [h, increment (x i) (y i) (κ / 2)]

end Energy

-- claim: S13-result-4@1
/-- Theorem 5.1. On the periodic grid, ETD1 is the exact evolution with
the load frozen for one step. Its quadratic decreases at the negative
squared speed. On the invariant box this controls the quartic energy
increment, without a modal representation or a bound on the final vector. -/
theorem grid_energy (move : σ → Equiv.Perm ι) (ε δ : ℝ)
    (ρ : ℝ → ℝ) (hρ : ∀ r, 0 ≤ r → 0 ≤ ρ r) (h : Fin d → ℝ) (y : σ → Fin d → ℝ)
    {κ τ : ℝ} (hκ : 2 ≤ κ) (hτ : 0 < τ)
    (u : ℕ → ι → ℝ) (init : ∀ i, |u 0 i| ≤ 1)
    (steps : ∀ n, u (n+1) = etdOne (grid move ε δ ρ h y) κ τ (u n)) (n : ℕ) :
    energy (minusDiff (grid move ε δ ρ h y)) (u (n+1)) ≤
      energy (minusDiff (grid move ε δ ρ h y)) (u n) := by
  let w := grid move ε δ ρ h y
  have hw : ∀ i j, w i j = w j i := weights_symm _ _
  have bound := discrete_box move ε δ ρ hρ h y hκ hτ u init (fun m => Or.inl (steps m))
  have hQ := dissipate (generator w κ) (generator_symmetric hw κ)
    (reaction κ ∘ u n) (u n) hτ.le
  rw [duhamel (generator w κ) (continuous_const.continuousOn (s := Icc 0 τ)) _
    (show τ ∈ Icc 0 τ from ⟨hτ.le, le_rfl⟩)] at hQ
  apply sub_nonpos.mp
  apply (compare_quadratic w hκ (u n) (u (n+1)) (bound n) (bound (n+1))).trans
  rw [steps n]
  exact sub_nonpos.mpr hQ
#print axioms grid_energy

end NonLocalLib.Application.S13Grid
