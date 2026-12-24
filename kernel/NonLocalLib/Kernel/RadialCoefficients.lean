module

public import NonLocalLib.Kernel.RadialSystem
public import NonLocalLib.Kernel.RadialSobolev
public import Mathlib.MeasureTheory.Function.Holder

/-!
# Spatially varying coefficients and second-order compositions

A bounded measurable coefficient multiplies the physical field. The two
Fourier maps surrounding the multiplication are necessary for a nonconstant
coefficient. The first derivative maps order one to zero, the outer one
maps order zero to minus one.
-/

@[expose] public section

noncomputable section

open MeasureTheory FourierTransform Filter Topology
open scoped ENNReal SchwartzMap LineDeriv

namespace NonLocalLib.Kernel.RadialDerivative

variable {E ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [Fintype ι]
    {K : ℝ → ℝ → ℝ}

abbrev Coeff (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] :=
  Lp ℂ ∞ (volume : Measure E)

/-- Pointwise multiplication with a physical L∞ coefficient. -/
def multiply (a : Coeff E) : Data E →L[ℂ] Data E :=
  (ContinuousLinearMap.lsmul ℂ ℂ).holderL volume ∞ 2 2 a

theorem multiply_ae (a : Coeff E) (u : Data E) :
    ⇑(multiply a u) =ᵐ[volume] fun x => a x * u x :=
  (ContinuousLinearMap.lsmul ℂ ℂ).coeFn_holder (r := 2) a u

/-- Multiplication conjugated by the Fourier transform on L². -/
def scalar (a : Coeff E) : Data E →L[ℂ] Data E :=
  fourierCLM ℂ (Data E) ∘L multiply a ∘L fourierInvCLM ℂ (Data E)

theorem scalar_ae (a : Coeff E) (u : Data E) :
    ⇑(𝓕⁻ (scalar a u) : Data E) =ᵐ[volume] fun x => a x * (𝓕⁻ u : Data E) x := by
  change ⇑(𝓕⁻ (𝓕 (multiply a (𝓕⁻ u))) : Data E) =ᵐ[volume] _
  rw [fourierInv_fourier_eq]
  exact multiply_ae _ _

/-- Each tensor entry acts in physical space before summing the row. -/
def tensor (A : ι → ι → Coeff E) (u : ι → Data E) : ι → Data E :=
  fun i => ∑ j, scalar (A i j) (u j)

theorem tensor_ae (A : ι → ι → Coeff E) (u : ι → Data E) (i : ι) :
    ⇑(𝓕⁻ (tensor A u i) : Data E) =ᵐ[volume]
      fun x => ∑ j, A i j x * (𝓕⁻ (u j) : Data E) x := by
  unfold tensor
  rw [fourierInv_sum]
  refine (Lp.coeFn_finsetSum _ _).trans ?_
  refine (eventuallyEq_sum fun j _ => scalar_ae (A i j) (u j)).trans ?_
  filter_upwards with x
  simp only [Finset.sum_apply]

theorem tensor_continuous (A : ι → ι → Coeff E) : Continuous (tensor A) := by
  apply continuous_pi
  intro i
  exact continuous_finsetSum _ fun j _ => (scalar (A i j)).continuous.comp (continuous_apply j)

theorem tensor_neg (A : ι → ι → Coeff E) (u : ι → Data E) : tensor A (-u) = -tensor A u := by
  funext i
  simp [tensor, Finset.sum_neg_distrib]

/-- The limit of the outer divergence in the H⁻¹ chart decodes to the
sum of distributional derivatives of the physical flux components. -/
theorem realize_div (b : OrthonormalBasis ι ℝ E) (w : ι → Data E) :
    realize (-1) (div (tangent b) w) =
      ∑ i, ∂_{b i} ((𝓕⁻ (w i) : Data E) : 𝓢'(E, ℂ)) := by
  rw [← realizeL_apply, div, map_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [realizeL_apply]
  simpa only [zero_sub, realize_zero, tangent] using realize_local 0 (b.orthonormal.1 i) (w i)

theorem realize_curl (b : OrthonormalBasis (Fin 3) ℝ E) (w : Fin 3 → Data E) (i : Fin 3) :
    realize (-1) (curl (tangent b) w i) =
      ∂_{b (i + 1)} ((𝓕⁻ (w (i + 2)) : Data E) : 𝓢'(E, ℂ)) -
      ∂_{b (i + 2)} ((𝓕⁻ (w (i + 1)) : Data E) : 𝓢'(E, ℂ)) := by
  rw [← realizeL_apply, curl, map_sub, realizeL_apply, realizeL_apply]
  have h (j l : Fin 3) :
      realize (-1) (tangent b j (w l)) =
        ∂_{b j} ((𝓕⁻ (w l) : Data E) : 𝓢'(E, ℂ)) := by
    simpa only [zero_sub, realize_zero, tangent] using realize_local 0 (b.orthonormal.1 j) (w l)
  rw [h, h]

/-- The coefficient may couple frequencies. Only its boundedness is used. -/
theorem div_tensor_limit (h : Shrinking E K) (b : OrthonormalBasis ι ℝ E)
    (A : ι → ι → Coeff E) (u : Data E) :
    Tendsto (fun δ => div (axes b (K δ)) (tensor A (-grad (axes b (K δ)) u)))
      (𝓝[>] 0) (𝓝 (-div (tangent b) (tensor A (grad (tangent b) u)))) := by
  have hg := (grad_limit h b (tendsto_const_nhds (x := u))).neg
  have hc := (tensor_continuous A).continuousAt.tendsto.comp hg
  have hd := div_limit h b hc
  simpa only [Function.comp_apply, tensor_neg, div, Pi.neg_apply, map_neg,
    Finset.sum_neg_distrib] using hd

theorem grad_scalar_limit (h : Shrinking E K) (b : OrthonormalBasis ι ℝ E)
    (a : Coeff E) (v : ι → Data E) :
    Tendsto (fun δ => grad (axes b (K δ)) (scalar a (-div (axes b (K δ)) v)))
      (𝓝[>] 0) (𝓝 (-grad (tangent b) (scalar a (div (tangent b) v)))) := by
  have hd := (div_limit h b (tendsto_const_nhds (x := v))).neg
  have hc := (scalar a).continuous.continuousAt.tendsto.comp hd
  have hg := grad_limit h b hc
  have hneg (w : Data E) : grad (tangent b) (-w) = -grad (tangent b) w := by
    funext i
    exact map_neg (tangent b i) w
  simpa only [Function.comp_apply, map_neg, hneg] using hg

theorem curl_tensor_limit (h : Shrinking E K) (b : OrthonormalBasis (Fin 3) ℝ E)
    (A : Fin 3 → Fin 3 → Coeff E) (v : Fin 3 → Data E) :
    Tendsto (fun δ => curl (axes b (K δ)) (tensor A (curl (axes b (K δ)) v)))
      (𝓝[>] 0) (𝓝 (curl (tangent b) (tensor A (curl (tangent b) v)))) := by
  have ht := curl_limit h b (tendsto_const_nhds (x := v))
  exact curl_limit h b ((tensor_continuous A).continuousAt.tendsto.comp ht)

end NonLocalLib.Kernel.RadialDerivative
