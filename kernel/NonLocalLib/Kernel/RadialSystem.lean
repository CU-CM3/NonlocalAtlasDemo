module

public import NonLocalLib.Kernel.RadialFourier
import Mathlib.Tactic.Ring

/-!
# Vector operators assembled from the directional multipliers

A vector field has a finite list of complex L² components. The formulas use
the same weighted coordinates on each component. For curl the index is
cyclic modulo three in an oriented orthonormal frame.
-/

@[expose] public section

noncomputable section

open Filter Topology

namespace NonLocalLib.Kernel.RadialDerivative

variable {E ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    [Fintype ι] {k : ℝ → ℝ} {K : ℝ → ℝ → ℝ}

abbrev Frame (E ι : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] :=
  ι → Data E →L[ℂ] Data E

def axes (b : OrthonormalBasis ι ℝ E) (k : ℝ → ℝ) : Frame E ι :=
  fun i => component k (b i)

def tangent (b : OrthonormalBasis ι ℝ E) : Frame E ι := fun i => localComponent (b i)

def grad (P : Frame E ι) (u : Data E) : ι → Data E := fun i => P i u

def div (P : Frame E ι) (v : ι → Data E) : Data E := ∑ i, P i (v i)

def curl (P : Frame E (Fin 3)) (v : Fin 3 → Data E) : Fin 3 → Data E :=
  fun i => P (i + 1) (v (i + 2)) - P (i + 2) (v (i + 1))

/-- Joint convergence of fields and horizon suffices at first order. -/
theorem grad_limit (h : Shrinking E K) (b : OrthonormalBasis ι ℝ E)
    {u : ℝ → Data E} {u₀ : Data E} (hu : Tendsto u (𝓝[>] 0) (𝓝 u₀)) :
    Tendsto (fun δ => grad (axes b (K δ)) (u δ)) (𝓝[>] 0) (𝓝 (grad (tangent b) u₀)) :=
  tendsto_pi_nhds.mpr fun i => moving_limit h (b.orthonormal.1 i) hu

theorem div_limit (h : Shrinking E K) (b : OrthonormalBasis ι ℝ E)
    {v : ℝ → ι → Data E} {v₀ : ι → Data E} (hv : Tendsto v (𝓝[>] 0) (𝓝 v₀)) :
    Tendsto (fun δ => div (axes b (K δ)) (v δ)) (𝓝[>] 0) (𝓝 (div (tangent b) v₀)) := by
  apply tendsto_finsetSum
  intro i _
  exact moving_limit h (b.orthonormal.1 i) (tendsto_pi_nhds.mp hv i)

theorem curl_limit (h : Shrinking E K) (b : OrthonormalBasis (Fin 3) ℝ E)
    {v : ℝ → Fin 3 → Data E} {v₀ : Fin 3 → Data E} (hv : Tendsto v (𝓝[>] 0) (𝓝 v₀)) :
    Tendsto (fun δ => curl (axes b (K δ)) (v δ)) (𝓝[>] 0) (𝓝 (curl (tangent b) v₀)) := by
  apply tendsto_pi_nhds.mpr
  intro i
  exact (moving_limit h (b.orthonormal.1 (i + 1)) (tendsto_pi_nhds.mp hv (i + 2))).sub
    (moving_limit h (b.orthonormal.1 (i + 2)) (tendsto_pi_nhds.mp hv (i + 1)))

/-- The formula for divergence paired with a scalar gives the negative gradient. -/
theorem div_pair (hk : Isotropic.Profile E k) (b : OrthonormalBasis ι ℝ E)
    (v : ι → Data E) (u : Data E) :
    inner ℂ (div (axes b k) v) u = ∑ i, inner ℂ (v i) (-grad (axes b k) u i) := by
  rw [div, sum_inner]
  exact Finset.sum_congr rfl fun i _ => skew hk (b.orthonormal.1 i) (v i) u

/-- Reindex the two cross terms of the curl. The antisymmetry of each
directional multiplier cancels the sign of the cross product. -/
theorem curl_pair (hk : Isotropic.Profile E k) (b : OrthonormalBasis (Fin 3) ℝ E)
    (v w : Fin 3 → Data E) :
    (∑ i, inner ℂ (curl (axes b k) v i) (w i)) =
      ∑ i, inner ℂ (v i) (curl (axes b k) w i) := by
  have hs (i j l : Fin 3) :
      inner ℂ (axes b k i (v j)) (w l) = -inner ℂ (v j) (axes b k i (w l)) := by
    rw [← inner_neg_right]
    exact skew hk (b.orthonormal.1 i) _ _
  simp only [Fin.sum_univ_three, curl, inner_sub_left, inner_sub_right, hs]
  change (-inner ℂ (v 2) (axes b k 1 (w 0)) - -inner ℂ (v 1) (axes b k 2 (w 0))) +
      (-inner ℂ (v 0) (axes b k 2 (w 1)) - -inner ℂ (v 2) (axes b k 0 (w 1))) +
      (-inner ℂ (v 1) (axes b k 0 (w 2)) - -inner ℂ (v 0) (axes b k 1 (w 2))) =
    (inner ℂ (v 0) (axes b k 1 (w 2)) - inner ℂ (v 0) (axes b k 2 (w 1))) +
      (inner ℂ (v 1) (axes b k 2 (w 0)) - inner ℂ (v 1) (axes b k 0 (w 2))) +
      (inner ℂ (v 2) (axes b k 0 (w 1)) - inner ℂ (v 2) (axes b k 1 (w 0)))
  ring

end NonLocalLib.Kernel.RadialDerivative
