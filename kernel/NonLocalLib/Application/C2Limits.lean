module

public import NonLocalLib.Kernel.RadialCoefficients

/-!
# C2, first and second order limits in §5.2.2

Data are L² equivalence classes. At order t the class u represents
`realize t u`, with unique coordinates by `sobolevEquiv`. Strong convergence
of chart differences is physical Bessel potential convergence by
`bessel_difference`. A first derivative changes the order by one.
-/

public section

open NonLocalLib.Kernel.RadialDerivative Filter Topology

namespace NonLocalLib.Application.C2Limits

variable {E ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [Fintype ι]
    {K : ℝ → ℝ → ℝ}

-- claim: C2-C5.4@2
/-- Corollary 5.4, (5.14), pp. 27–28. Strong first-order limits
in L² Fourier coordinates for the divergence, gradient and their
negative adjoints, plus curl in an oriented three-dimensional frame.
The pairing equalities verify the signs, including the self-adjoint
curl. Inputs are the order-one Bessel coordinates of arbitrary H¹
fields. The general moment estimate is handled componentwise in
Proposition 5.6. No boundary value problem is addressed. -/
theorem firstOrder (h : Shrinking E K) (b : OrthonormalBasis ι ℝ E)
    (u : Data E) (v : ι → Data E) :
    Tendsto (fun δ => div (axes b (K δ)) v) (𝓝[>] 0) (𝓝 (div (tangent b) v)) ∧
    Tendsto (fun δ => -grad (axes b (K δ)) u) (𝓝[>] 0) (𝓝 (-grad (tangent b) u)) ∧
    Tendsto (fun δ => grad (axes b (K δ)) u) (𝓝[>] 0) (𝓝 (grad (tangent b) u)) ∧
    Tendsto (fun δ => -div (axes b (K δ)) v) (𝓝[>] 0) (𝓝 (-div (tangent b) v)) ∧
    (∀ᶠ δ in 𝓝[>] 0, inner ℂ (div (axes b (K δ)) v) u =
      ∑ i, inner ℂ (v i) (-grad (axes b (K δ)) u i)) ∧
    ∀ (c : OrthonormalBasis (Fin 3) ℝ E) (w : Fin 3 → Data E),
      Tendsto (fun δ => curl (axes c (K δ)) w) (𝓝[>] 0) (𝓝 (curl (tangent c) w)) ∧
      ∀ᶠ δ in 𝓝[>] 0, ∀ z : Fin 3 → Data E,
        (∑ i, inner ℂ (curl (axes c (K δ)) w i) (z i)) =
          ∑ i, inner ℂ (w i) (curl (axes c (K δ)) z i) := by
  have hd := div_limit h b (tendsto_const_nhds (x := v))
  have hg := grad_limit h b (tendsto_const_nhds (x := u))
  refine ⟨hd, hg.neg, hg, hd.neg, h.mono fun _ hk => div_pair hk.1 b v u, ?_⟩
  intro c w
  exact ⟨curl_limit h c (tendsto_const_nhds (x := w)),
    h.mono fun _ hk z => curl_pair hk.1 c w z⟩

#print axioms firstOrder

-- claim: C2-C5.5@2
/-- Corollary 5.5, (5.15), p. 28. Prove all three strong limits
in the H⁻¹ Bessel chart on the whole space. The inputs represent H¹
fields. Coefficients are actual spatial L∞ classes, with tensor and
scalar multiplication between the derivatives. They need no positivity
or commutation assumption. Curl uses a three-dimensional frame.
This concerns operator actions, with no solution convergence claim. -/
theorem secondOrder (h : Shrinking E K) (b : OrthonormalBasis ι ℝ E)
    (A : ι → ι → Coeff E) (a : Coeff E) (u : Data E) (v : ι → Data E) :
    Tendsto (fun δ => div (axes b (K δ)) (tensor A (-grad (axes b (K δ)) u)))
      (𝓝[>] 0) (𝓝 (-div (tangent b) (tensor A (grad (tangent b) u)))) ∧
    Tendsto (fun δ => grad (axes b (K δ)) (scalar a (-div (axes b (K δ)) v)))
      (𝓝[>] 0) (𝓝 (-grad (tangent b) (scalar a (div (tangent b) v)))) ∧
    ∀ (c : OrthonormalBasis (Fin 3) ℝ E) (B : Fin 3 → Fin 3 → Coeff E)
      (w : Fin 3 → Data E),
      Tendsto (fun δ => curl (axes c (K δ)) (tensor B (curl (axes c (K δ)) w)))
        (𝓝[>] 0) (𝓝 (curl (tangent c) (tensor B (curl (tangent c) w)))) :=
  ⟨div_tensor_limit h b A u, grad_scalar_limit h b a v, fun c => curl_tensor_limit h c⟩

#print axioms secondOrder

end NonLocalLib.Application.C2Limits
