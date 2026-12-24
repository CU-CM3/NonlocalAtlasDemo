module

public import NonLocalLib.Kernel.RadialPrincipalValue
public import NonLocalLib.Kernel.RadialCoefficients

/-!
# Physical weak action of a heterogeneous divergence operator

The arguments u and v are the order-one Bessel coordinates of two H¹
fields. The trial field is linear, the test field is conjugate linear.
No symmetry of the coefficient tensor is needed.
-/

@[expose] public section

noncomputable section

open MeasureTheory FourierTransform TemperedDistribution Filter Topology
open scoped SchwartzMap LineDeriv

namespace NonLocalLib.Kernel.RadialDerivative.Weak

variable {E ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [Fintype ι]
    {K : ℝ → ℝ → ℝ} {k : ℝ → ℝ}

def gradient (P : Frame E ι) (u : Data E) (i : ι) : Data E := 𝓕⁻ (grad P u i)

def flux (P : Frame E ι) (A : ι → ι → Coeff E) (u : Data E) (i : ι) : Data E :=
  𝓕⁻ (tensor A (grad P u) i)

/-- A physical L² representative of the Bessel potential of the residual. -/
def potential (P : Frame E ι) (A : ι → ι → Coeff E) (u : Data E) : Data E :=
  𝓕⁻ (div P (tensor A (-grad P u)))

def action (P : Frame E ι) (A : ι → ι → Coeff E) (u : Data E) : 𝓢'(E, ℂ) :=
  realize (-1) (div P (tensor A (-grad P u)))

theorem action_bessel (P : Frame E ι) (A : ι → ι → Coeff E) (u : Data E) :
    besselPotential E ℂ (-1) (action P A u) = (potential P A u : 𝓢'(E, ℂ)) :=
  bessel_realize (-1) _

theorem test_bessel (v : Data E) :
    besselPotential E ℂ 1 (physical v : 𝓢'(E, ℂ)) = (𝓕⁻ v : Data E) := by
  rw [physical_realize, bessel_realize]

theorem gradient_local (b : OrthonormalBasis ι ℝ E) (u : Data E) (i : ι) :
    (gradient (tangent b) u i : 𝓢'(E, ℂ)) = ∂_{b i} (physical u : 𝓢'(E, ℂ)) := by
  rw [physical_realize]
  simpa only [gradient, grad, tangent, sub_self, realize_zero] using
    realize_local 1 (b.orthonormal.1 i) u

theorem flux_ae (P : Frame E ι) (A : ι → ι → Coeff E) (u : Data E) (i : ι) :
    ⇑(flux P A u i) =ᵐ[volume] fun x => ∑ j, A i j x * gradient P u j x :=
  tensor_ae A (grad P u) i

theorem action_local (b : OrthonormalBasis ι ℝ E) (A : ι → ι → Coeff E) (u : Data E) :
    action (tangent b) A u =
      -(∑ i, ∂_{b i} (flux (tangent b) A u i : 𝓢'(E, ℂ))) := by
  have h (P : Frame E ι) (w : ι → Data E) : div P (-w) = -div P w := by
    simp only [div, Pi.neg_apply, map_neg, Finset.sum_neg_distrib]
  rw [action, tensor_neg, h, ← realizeL_apply, map_neg, realizeL_apply, realize_div]
  rfl

theorem potential_limit (h : Shrinking E K) (b : OrthonormalBasis ι ℝ E)
    (A : ι → ι → Coeff E) (u : Data E) :
    Tendsto (fun δ => potential (axes b (K δ)) A u)
      (𝓝[>] 0) (𝓝 (potential (tangent b) A u)) := by
  have ht : Tendsto (fun δ => potential (axes b (K δ)) A u) (𝓝[>] 0)
      (𝓝 (𝓕⁻ (-div (tangent b) (tensor A (grad (tangent b) u))))) :=
    continuous_fourierInv.continuousAt.tendsto.comp (div_tensor_limit h b A u)
  simpa only [potential, tensor_neg, div, Pi.neg_apply, map_neg, Finset.sum_neg_distrib] using ht

omit [Fintype ι] in
theorem inner_inv (u v : Data E) :
    inner ℂ (𝓕⁻ u) (𝓕⁻ v) = inner ℂ u v := by
  rw [← Lp.inner_fourier_eq (𝓕⁻ u) (𝓕⁻ v), fourier_fourierInv_eq, fourier_fourierInv_eq]

/-- One summand of the physical weak form. Each derivative is the
centered spatial integral. -/
def term (b : OrthonormalBasis ι ℝ E) (k : ℝ → ℝ) (A : ι → ι → Coeff E)
    (u v : Data E) (i : ι) (x : E) : ℂ :=
  inner ℂ (derivative k (b i) (physical v) x)
    (∑ j, A i j x * derivative k (b j) (physical u) x)

theorem term_ae (hk : Isotropic.Profile E k) (b : OrthonormalBasis ι ℝ E)
    (A : ι → ι → Coeff E) (u v : Data E) (i : ι) :
    (fun x => inner ℂ (gradient (axes b k) v i x) (flux (axes b k) A u i x)) =ᵐ[volume]
      term b k A u v i := by
  have hc (w : Data E) (j : ι) :
      ⇑(gradient (axes b k) w j) =ᵐ[volume] derivative k (b j) (physical w) :=
    integral_component_ae hk (b.orthonormal.1 j) w
  filter_upwards [hc v i, ae_all_iff.mpr (hc u), flux_ae (axes b k) A u i]
    with x hv hu hf
  simp only [hv, hf, hu, term]

theorem term_integrable (hk : Isotropic.Profile E k) (b : OrthonormalBasis ι ℝ E)
    (A : ι → ι → Coeff E) (u v : Data E) (i : ι) :
    Integrable (term b k A u v i) volume :=
  (L2.integrable_inner (𝕜 := ℂ) (gradient (axes b k) v i) (flux (axes b k) A u i)).congr
    (term_ae hk b A u v i)

/-- Integration by parts, with only the second moment imposed on the profile. -/
theorem weak_action (hk : Isotropic.Profile E k) (b : OrthonormalBasis ι ℝ E)
    (A : ι → ι → Coeff E) (u v : Data E) :
    (∫ x, ∑ i, term b k A u v i x) = inner ℂ (𝓕⁻ v) (potential (axes b k) A u) := by
  rw [integral_finsetSum _ (fun i _ => term_integrable hk b A u v i), potential,
    inner_inv, tensor_neg, div, inner_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [integral_congr_ae (term_ae hk b A u v i).symm, ← L2.inner_def, gradient, flux,
    inner_inv, Pi.neg_apply, map_neg]
  exact skew hk (b.orthonormal.1 i) _ _

theorem local_skew (h : Shrinking E K) {e : E} (he : ‖e‖ = 1) (u v : Data E) :
    inner ℂ (localComponent e u) v = inner ℂ u (-(localComponent e v)) := by
  exact tendsto_nhds_unique_of_eventuallyEq
    ((moving_limit h he (tendsto_const_nhds (x := u))).inner (tendsto_const_nhds (x := v)))
    ((tendsto_const_nhds (x := u)).inner (moving_limit h he (tendsto_const_nhds (x := v))).neg)
    (h.mono fun _ hk => skew hk.1 he u v)

def localTerm (b : OrthonormalBasis ι ℝ E) (A : ι → ι → Coeff E)
    (u v : Data E) (i : ι) (x : E) : ℂ :=
  inner ℂ (gradient (tangent b) v i x) (flux (tangent b) A u i x)

theorem local_action (h : Shrinking E K) (b : OrthonormalBasis ι ℝ E)
    (A : ι → ι → Coeff E) (u v : Data E) :
    (∫ x, ∑ i, localTerm b A u v i x) = inner ℂ (𝓕⁻ v) (potential (tangent b) A u) := by
  have ht (i : ι) : Integrable (localTerm b A u v i) volume :=
    L2.integrable_inner (𝕜 := ℂ) (gradient (tangent b) v i) (flux (tangent b) A u i)
  rw [integral_finsetSum _ (fun i _ => ht i), potential, inner_inv, tensor_neg, div, inner_sum]
  apply Finset.sum_congr rfl
  intro i _
  unfold localTerm
  rw [← L2.inner_def, gradient, flux, inner_inv, Pi.neg_apply, map_neg]
  exact local_skew h (b.orthonormal.1 i) _ _

/-- Uniformity is in H¹ tests with bounded norm. The input u is fixed. -/
theorem uniform (h : Shrinking E K) (b : OrthonormalBasis ι ℝ E)
    (A : ι → ι → Coeff E) (u : Data E) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ δ in 𝓝[>] 0, ∀ v : Data E, ‖v‖ ≤ 1 →
      ‖(∫ x, ∑ i, term b (K δ) A u v i x) -
        (∫ x, ∑ i, localTerm b A u v i x)‖ < ε := by
  filter_upwards [h, (potential_limit h b A u).eventually (Metric.ball_mem_nhds _ hε)]
    with δ hk hδ
  intro v hv
  rw [weak_action hk.1, local_action h, ← inner_sub_right]
  rw [dist_eq_norm] at hδ
  have hn : ‖𝓕⁻ v‖ ≤ 1 := by
    rw [← Lp.norm_fourier_eq (𝓕⁻ v), fourier_fourierInv_eq]
    exact hv
  exact lt_of_le_of_lt ((norm_inner_le_norm _ _).trans
    (mul_le_of_le_one_left (norm_nonneg _) hn)) hδ

end NonLocalLib.Kernel.RadialDerivative.Weak
