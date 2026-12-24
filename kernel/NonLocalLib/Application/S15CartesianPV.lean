module

public import NonLocalLib.Application.S15Cartesian
public import Mathlib.MeasureTheory.Integral.IntegrableOn
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-!
# S15 · One-sided interpolation and the symmetric principal value

Du, Tao, Tian and Yang, IMA J. Numer. Anal. 39 (2019), 607–625.
https://doi.org/10.1093/imanum/dry011

The one-sided increment in (1.2) can require a principal value. For
quadratic data, symmetric excision converges to the paired integral of
§3.2. In (3.2) the center sample of the divided increment is set to zero.
The sum includes all overlapping hats, as in the full-stencil claim.
-/

@[expose] public section

noncomputable section
namespace NonLocalLib.Application.S15.Cartesian
open MeasureTheory Set NonLocalLib.Kernel NonLocalLib.Kernel.SymmetricMoments Filter Topology

variable {d N : ℕ} {h R ε : ℝ} {ρ : ℝ → ℝ}
variable {μ : Measure (Fin d → ℝ)}

def tail (ε : ℝ) : Set (Fin d → ℝ) := {y | ε^2 < lengthSq y}

lemma tail_measurable (ε : ℝ) : MeasurableSet (tail (d := d) ε) :=
  measurableSet_lt measurable_const lengthSq_measurable

lemma lengthSq_neg (y : Fin d → ℝ) : lengthSq (-y) = lengthSq y := by
  simp [lengthSq]

lemma oneNorm_neg (y : Fin d → ℝ) : oneNorm (-y) = oneNorm y := by
  simp [oneNorm]

lemma radial_neg (hρ : AntitoneOn ρ (Ioo 0 R)) (f : (Fin d → ℝ) → ℝ) :
    (∫ y, f (-y) ∂radial d R ρ) = ∫ y, f y ∂radial d R ρ :=
  integral_symmetry hρ (MeasurableEquiv.neg (Fin d → ℝ))
    (Measure.measurePreserving_neg (volume : Measure (Fin d → ℝ))) lengthSq_neg f

lemma tail_coordinate (hi : Integrable lengthSq μ) (hε : 0 < ε) (j : Fin d) :
    IntegrableOn (fun y => y j) (tail ε) μ := by
  refine ((hi.integrableOn (s := tail ε)).const_mul ε⁻¹).mono'
    (measurable_pi_apply j).aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem (tail_measurable ε)] with y hy
  change ε^2 < lengthSq y at hy
  rw [Real.norm_eq_abs, ← div_eq_inv_mul, le_div_iff₀ hε]
  nlinarith [coord_sq_le y j, sq_abs (y j), sq_nonneg (|y j| - ε)]

lemma tail_term (hi : Integrable lengthSq μ) (hε : 0 < ε) (x : Fin d → ℝ)
    (k l : Fin d) :
    IntegrableOn (fun y => (x k + y k) * (x l + y l) - x k * x l) (tail ε) μ := by
  have ha := (tail_coordinate hi hε l).const_mul (x k)
  have hb := (tail_coordinate hi hε k).mul_const (x l)
  have hc := (product_integrable hi k l).integrableOn (s := tail ε)
  refine IntegrableOn.congr_fun ((ha.add hb).add hc) ?_ (tail_measurable ε)
  intro y _
  dsimp
  ring

lemma tail_forward (hi : Integrable lengthSq μ) (hε : 0 < ε)
    (M : Fin d → Fin d → ℝ) (x : Fin d → ℝ) :
    IntegrableOn (fun y => quadratic M (x + y) - quadratic M x) (tail ε) μ := by
  simp only [quadratic, Pi.add_apply, ← Finset.sum_sub_distrib, ← mul_sub]
  exact integrable_finsetSum _ fun k _ =>
    integrable_finsetSum _ fun l _ => (tail_term hi hε x k l).const_mul (M k l)

lemma pair_integrable (hi : Integrable lengthSq μ)
    (M : Fin d → Fin d → ℝ) (x : Fin d → ℝ) :
    Integrable (increment (quadratic M) x) μ := by
  unfold increment
  simp only [quadratic_pair]
  exact integrable_finsetSum _ fun k _ =>
    integrable_finsetSum _ fun l _ => (product_integrable hi k l).const_mul _

def cutIntegral (R : ℝ) (ρ : ℝ → ℝ) (u : (Fin d → ℝ) → ℝ) (x : Fin d → ℝ) (ε : ℝ) :=
  2 * ∫ y in {y : Fin d → ℝ | ε^2 < lengthSq y ∧ lengthSq y < R^2},
    ρ (Real.sqrt (lengthSq y)) * (u (x + y) - u x)

lemma cut_measure (hR : 0 < R) (hρ : AntitoneOn ρ (Ioo 0 R))
    (hn : ∀ r ∈ Ioo 0 R, 0 ≤ ρ r) (u : (Fin d → ℝ) → ℝ) (x : Fin d → ℝ) (ε : ℝ) :
    cutIntegral R ρ u x ε = 2 * ∫ y in tail ε, u (x + y) - u x ∂radial d R ρ := by
  let F (y : Fin d → ℝ) := u (x + y) - u x
  have hz : (tail ε).indicator F 0 = 0 := by simp [Set.indicator, F]
  unfold cutIntegral
  congr 1
  rw [← integral_indicator (tail_measurable ε), integral_radial hR hρ hn _ hz]
  change (∫ y in tail ε ∩ {y | lengthSq y < R^2},
    ρ (Real.sqrt (lengthSq y)) * F y) = _
  rw [← Measure.restrict_restrict (tail_measurable ε), ← integral_indicator (tail_measurable ε)]
  apply integral_congr_ae
  exact Filter.Eventually.of_forall fun y => by simp [Set.indicator, F]

lemma cut_pair (hi : Integrable lengthSq (radial d R ρ)) (hε : 0 < ε)
    (hρ : AntitoneOn ρ (Ioo 0 R)) (M : Fin d → Fin d → ℝ) (x : Fin d → ℝ) :
    (2 * ∫ y in tail ε, quadratic M (x + y) - quadratic M x ∂radial d R ρ) =
      ∫ y in tail ε, increment (quadratic M) x y ∂radial d R ρ := by
  let F (y : Fin d → ℝ) := quadratic M (x + y) - quadratic M x
  let G (y : Fin d → ℝ) := quadratic M (x - y) - quadratic M x
  have he (y) : increment (quadratic M) x y = F y + G y := by unfold F G increment; ring
  have hF : IntegrableOn F (tail ε) (radial d R ρ) := tail_forward hi hε M x
  have hG : IntegrableOn G (tail ε) (radial d R ρ) := by
    have h : IntegrableOn (increment (quadratic M) x) (tail ε) (radial d R ρ) :=
      (pair_integrable hi M x).integrableOn
    refine (h.sub hF).congr_fun ?_ (tail_measurable ε)
    intro y _
    simp only [Pi.sub_apply, he, add_sub_cancel_left]
  have hs : (∫ y in tail ε, G y ∂radial d R ρ) = ∫ y in tail ε, F y ∂radial d R ρ := by
    rw [← integral_indicator (tail_measurable ε), ← integral_indicator (tail_measurable ε),
      ← radial_neg hρ ((tail ε).indicator F)]
    apply integral_congr_ae
    exact Filter.Eventually.of_forall fun y => by
      simp [Set.indicator, tail, lengthSq_neg, F, G, sub_eq_add_neg]
  simp only [he]
  rw [integral_add hF hG, hs, two_mul]

lemma tendsto_tail {f : (Fin d → ℝ) → ℝ} (hi : Integrable f μ) (hf : f 0 = 0) :
    Tendsto (fun ε => ∫ y in tail ε, f y ∂μ) (𝓝[>] 0) (𝓝 (∫ y, f y ∂μ)) := by
  simp_rw [← integral_indicator (tail_measurable _)]
  apply tendsto_integral_filter_of_dominated_convergence (fun x => ‖f x‖)
    (Filter.Eventually.of_forall fun ε =>
      (hi.indicator (tail_measurable ε)).aestronglyMeasurable) _ hi.norm
  · refine Filter.Eventually.of_forall fun y => ?_
    by_cases hy : lengthSq y = 0
    · rw [zero_of_lengthSq hy]
      simpa only [Set.indicator, hf, ite_self] using
        (tendsto_const_nhds (x := (0 : ℝ)) (f := 𝓝[>] (0 : ℝ)))
    have hp : 0 < lengthSq y := lt_of_le_of_ne (lengthSq_nonneg _) (Ne.symm hy)
    have ht : Tendsto (fun ε : ℝ => ε ^ 2) (𝓝[>] 0) (𝓝 0) :=
      tendsto_nhdsWithin_of_tendsto_nhds (by
        simpa using ((show Tendsto (fun x : ℝ => x) (𝓝 0) (𝓝 0) from tendsto_id).pow 2))
    apply tendsto_const_nhds.congr'
    filter_upwards [ht.eventually (Iio_mem_nhds hp)] with ε hε
    exact (Set.indicator_of_mem (show y ∈ tail ε from hε) f).symm
  · exact Filter.Eventually.of_forall fun ε => Filter.Eventually.of_forall fun y => by
      by_cases hy : y ∈ tail ε <;> simp [hy]

theorem principal_value (hR : 0 < R) (hρ : AntitoneOn ρ (Ioo 0 R))
    (hn : ∀ r ∈ Ioo 0 R, 0 ≤ ρ r) (hm : Normalized d R ρ)
    (M : Fin d → Fin d → ℝ) (x : Fin d → ℝ) :
    Tendsto (cutIntegral R ρ (quadratic M) x) (𝓝[>] 0)
      (𝓝 (continuum R ρ (quadratic M) x)) := by
  have hi := lengthSq_integrable (normalized_moment hR hρ hn hm)
  rw [continuum_eq hR hρ hn]
  refine (tendsto_tail (pair_integrable hi M x) (by simp [increment, two_mul])).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ε hε
  rw [cut_measure hR hρ hn, cut_pair hi (show 0 < ε from hε) hρ]

/-! ## Reindex the negative offsets and recover the one-sided interpolation -/

def reverseNode (p : Stencil d N) : Stencil d N :=
  ⟨fun j => opposite (p.val j), by
    obtain ⟨j, hj⟩ := p.property
    exact ⟨j,neg_ne_zero.mpr hj⟩⟩

lemma reverseNode_involutive :
    Function.Involutive (reverseNode (d := d) (N := N)) := by
  intro p
  exact Subtype.ext (funext fun j => opposite_twice (p.val j))

lemma offset_reverse (p : Stencil d N) : offset h (reverseNode p) = -offset h p := by
  funext j
  simp [offset, point, reverseNode, opposite]

lemma basis_reverse (p : Stencil d N) (y : Fin d → ℝ) :
    basis h (reverseNode p) (-y) = basis h p y := by
  simp [basis, tensor, reverseNode, hat_opposite]

lemma weights_reverse (hρ : AntitoneOn ρ (Ioo 0 R)) (p : Stencil d N) :
    weights (radial d R ρ) (basis h) (offset h) (reverseNode p) =
      weights (radial d R ρ) (basis h) (offset h) p := by
  rw [weights, weights, beta, beta, ← radial_neg hρ
    (fun y => basis h (reverseNode p) y * W y), offset_reverse]
  simp only [basis_reverse, W, lengthSq_neg, oneNorm_neg]

lemma discrete_forward (hR : 0 < R) (hρ : AntitoneOn ρ (Ioo 0 R))
    (hn : ∀ r ∈ Ioo 0 R, 0 ≤ ρ r) (N : ℕ) (h : ℝ)
    (u : (Fin d → ℝ) → ℝ) (x : Fin d → ℝ) :
    discrete N R h ρ u x =
    2 * ∑ p : Stencil d N, weights (radial d R ρ) (basis h) (offset h) p *
      (u (x + offset h p) - u x) := by
  let w (p : Stencil d N) := weights (radial d R ρ) (basis h) (offset h) p
  let H (p : Stencil d N) := w p * (u (x + offset h p) - u x)
  let e := Function.Involutive.toPerm _ (reverseNode_involutive (d := d) (N := N))
  have hs (p : Stencil d N) : H (e p) = w p * (u (x - offset h p) - u x) := by
    change H (reverseNode p) = _
    unfold H w
    rw [weights_reverse hρ, offset_reverse, sub_eq_add_neg x]
  rw [discrete_eq hR hρ hn]
  change (∑ p : Stencil d N, w p * increment u x (offset h p)) = 2 * ∑ p, H p
  rw [two_mul, ← Equiv.sum_comp e H]
  conv_rhs => lhs; rw [Equiv.sum_comp e H]
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro p _
  rw [hs]
  unfold H increment
  ring

/-- The actual divided interpolation, with the central sample omitted. -/
def interpolate (N : ℕ) (h : ℝ) (u : (Fin d → ℝ) → ℝ) (x y : Fin d → ℝ) : ℝ :=
  ∑ p : Stencil d N, (u (x + offset h p) - u x) / W (offset h p) * basis h p y

/-- The one-sided rule (3.2). -/
def oneSided (N : ℕ) (R h : ℝ) (ρ : ℝ → ℝ)
    (u : (Fin d → ℝ) → ℝ) (x : Fin d → ℝ) : ℝ :=
  2 * ∫ y in {y : Fin d → ℝ | lengthSq y < R^2},
    ρ (Real.sqrt (lengthSq y)) * (interpolate N h u x y * W y)

lemma interpolation_integral (hh : 0 < h) (hR : 0 < R) (hN : R ≤ (N : ℝ) * h)
    (hρ : AntitoneOn ρ (Ioo 0 R)) (hn : ∀ r ∈ Ioo 0 R, 0 ≤ ρ r)
    (hm : Normalized d R ρ) (u : (Fin d → ℝ) → ℝ) (x : Fin d → ℝ) :
    oneSided N R h ρ u x = discrete N R h ρ u x := by
  have hi := lengthSq_integrable (normalized_moment hR hρ hn hm)
  have hφ := reproduce_ae hh hR hN (radial_support (d := d) hρ hR)
  have hβ := basis_integrable hh hi hφ
  let v (p : Stencil d N) := (u (x + offset h p) - u x) / W (offset h p)
  rw [oneSided, ← integral_radial hR hρ hn (fun y => interpolate N h u x y * W y)
    (by simp [W, lengthSq]), discrete_forward hR hρ hn]
  congr 1
  simp only [interpolate, Finset.sum_mul, mul_assoc]
  rw [integral_finsetSum _ (fun p _ => (hβ p).const_mul (v p))]
  apply Finset.sum_congr rfl
  intro p _
  rw [integral_const_mul, weights, beta]
  unfold v W
  rw [div_div_eq_mul_div]
  ring

-- claim: S15-result-3@1
/-- The same equality directly for the full one-sided interpolation of
(3.2) and the symmetric principal value of (1.2). The proof permits a
singular kernel with no integrable first moment. -/
theorem oneSidedExact (hh : 0 < h) (hR : 0 < R) (hρ : AntitoneOn ρ (Ioo 0 R))
    (hn : ∀ r ∈ Ioo 0 R, 0 ≤ ρ r) (hm : Normalized d R ρ)
    (M : Fin d → Fin d → ℝ) (x : Fin d → ℝ) :
    let v := oneSided ⌈R / h⌉₊ R h ρ (quadratic M) x
    Tendsto (cutIntegral R ρ (quadratic M) x) (𝓝[>] 0) (𝓝 v) ∧
      v = continuum R ρ (quadratic M) x ∧ v = 2 * ∑ j, M j j := by
  have hN : R ≤ (⌈R / h⌉₊ : ℝ) * h := (div_le_iff₀ hh).mp (Nat.le_ceil _)
  obtain ⟨he,ht⟩ := fullStencilExact hh hR hρ hn hm M x
  dsimp
  rw [interpolation_integral hh hR hN hρ hn hm, he]
  exact ⟨principal_value hR hρ hn hm M x, rfl, ht⟩

#print axioms principal_value
#print axioms interpolation_integral
#print axioms oneSidedExact

end NonLocalLib.Application.S15.Cartesian
