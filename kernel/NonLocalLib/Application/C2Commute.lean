module

public import NonLocalLib.Kernel.RadialCommutation

/-!
# C2, graph convergence for commuting linear operators

An input pair is a field and its transform in H¹ coordinates. An output
pair is the differentiated field and its transform in L² coordinates.
-/

public section

open NonLocalLib.Kernel.RadialDerivative

namespace NonLocalLib.Application.C2Commute

variable {E ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [Fintype ι]

-- claim: C2-L5.2@2
/-- Lemma 5.2, (5.16), pp. 28–29. Under common-domain commutation
in each direction, prove strong convergence for the field and its
image, with the output graph identity at each small horizon and
at the limit. The input graph acts in H¹ coordinates and the output
graph in L² coordinates. The graphs may represent partially defined
operators. Both adjoint signs are included, and curl is self-adjoint
as verified in Corollary 5.4. Verification of the hypotheses for
a particular unbounded operator remains a separate domain question. -/
theorem commutingLimits {K : ℝ → ℝ → ℝ} (h : Shrinking E K)
    {R S : Graph E} (hc : Commuting K R S) (b : OrthonormalBasis ι ℝ E)
    {u Lu : Data E} (hu : R.holds u Lu)
    {v Lv : ι → Data E} (hv : ∀ i, R.holds (v i) (Lv i)) :
    Tracked S (fun δ => div (axes b (K δ)) v) (fun δ => div (axes b (K δ)) Lv)
      (div (tangent b) v) (div (tangent b) Lv) ∧
    Tracked S (fun δ => -div (axes b (K δ)) v) (fun δ => -div (axes b (K δ)) Lv)
      (-div (tangent b) v) (-div (tangent b) Lv) ∧
    (∀ i, Tracked S (fun δ => grad (axes b (K δ)) u i) (fun δ => grad (axes b (K δ)) Lu i)
      (grad (tangent b) u i) (grad (tangent b) Lu i)) ∧
    (∀ i, Tracked S (fun δ => -grad (axes b (K δ)) u i) (fun δ => -grad (axes b (K δ)) Lu i)
      (-grad (tangent b) u i) (-grad (tangent b) Lu i)) ∧
    ∀ (c : OrthonormalBasis (Fin 3) ℝ E) (w Lw : Fin 3 → Data E),
      (∀ i, R.holds (w i) (Lw i)) → ∀ i,
      Tracked S (fun δ => curl (axes c (K δ)) w i) (fun δ => curl (axes c (K δ)) Lw i)
        (curl (tangent c) w i) (curl (tangent c) Lw i) := by
  have hd := hc.divergence h b hv
  have hg (i : ι) := hc.direction h (b.orthonormal.1 i) hu
  exact ⟨hd, hd.neg, hg, fun i => (hg i).neg, fun c _ _ hw => hc.rotation h c hw⟩

#print axioms commutingLimits

end NonLocalLib.Application.C2Commute
