module

public import NonLocalLib.Application.S15CartesianInterp
public import Mathlib.Analysis.Calculus.FDeriv.Symmetric
public import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# S15 · Integrating the weighted interpolation residual

Du, Tao, Tian and Yang, IMA J. Numer. Anal. 39 (2019), 607–625.
https://doi.org/10.1093/imanum/dry011

Both the continuum and discrete formulas split into the same Hessian
trace and a residual. The continuum formula agrees with the symmetric
principal value, allowing a singular kernel with finite second moment.
-/

@[expose] public section

noncomputable section
namespace NonLocalLib.Application.S15.Cartesian
open MeasureTheory Set Filter Topology NonLocalLib.Kernel NonLocalLib.Kernel.SymmetricMoments

variable {d N : ℕ} {h R M K B : ℝ} {x y z v : Site d} {D : Set (Site d)} {u : Site d → ℝ}
variable {ρ : ℝ → ℝ} {ε : ℝ}

lemma Profile.identity (P : Profile d R ρ) : IdentityMoment (radial d R ρ) :=
  normalized_moment P.horizon P.monotone P.nonnegative P.moment

lemma Profile.integrable (P : Profile d R ρ) : Integrable lengthSq (radial d R ρ) :=
  lengthSq_integrable P.identity

lemma Profile.support (P : Profile d R ρ) (hK : R ≤ K) :
    ∀ᵐ y ∂radial d R ρ, y ∈ Metric.closedBall (0 : Site d) K := by
  filter_upwards [radial_support (d := d) P.monotone P.horizon] with y hy
  rw [Metric.mem_closedBall,dist_zero_right]
  exact (norm_of_radial P.horizon hy).le.trans hK

lemma Profile.measurable_on {f : Site d → ℝ} (P : Profile d R ρ) (hK : R ≤ K)
    (hf : ContinuousOn f (Metric.closedBall 0 K)) :
    AEStronglyMeasurable f (radial d R ρ) := by
  rw [← Measure.restrict_eq_self_of_ae_mem (P.support hK)]
  exact hf.aestronglyMeasurable measurableSet_closedBall

lemma directional_integrable (P : Profile d R ρ) (u : Site d → ℝ) (x : Site d) :
    Integrable (directional 2 u x) (radial d R ρ) := by
  have he : directional 2 u x = quadratic (hessian u x) := funext (second_directional u x)
  rw [he]
  exact integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ =>
    (P.identity.integrable i j).const_mul _

lemma directional_trace (P : Profile d R ρ) (u : Site d → ℝ) (x : Site d) :
    (∫ y, directional 2 u x y ∂radial d R ρ) = laplacian u x := by
  simp_rw [second_directional,quadratic]
  rw [integral_finsetSum _ (fun i _ => integrable_finsetSum _
    (fun j _ => (P.identity.integrable i j).const_mul (hessian u x i j)))]
  apply Finset.sum_congr rfl
  intro i _
  rw [integral_finsetSum _ (fun j _ => (P.identity.integrable i j).const_mul (hessian u x i j))]
  simp [integral_const_mul,P.identity.entry,mul_ite]

lemma smooth_integrand (hu : SmoothAround D K u) (hx : x ∈ D) :
    ContinuousOn (increment u x) (Metric.closedBall (0 : Site d) K) := by
  intro y hy
  rw [Metric.mem_closedBall,dist_zero_right] at hy
  have hp := (hu _ hx y hy).continuousAt.comp (continuousAt_const.add continuousAt_id)
  have hm := (smooth_pair hu hx hy).2.continuousAt.comp (continuousAt_const.sub continuousAt_id)
  exact ((hp.add hm).sub continuousAt_const).continuousWithinAt

lemma defect_integrable (P : Profile d R ρ) (hu : SmoothAround D K u)
    (hb : FourthBound D K u B) (hB : 0 ≤ B) (hx : x ∈ D) (hK : R ≤ K) :
    Integrable (defect u x) (radial d R ρ) := by
  have hd : Continuous (directional 2 u x) := by
    rw [show directional 2 u x = quadratic (hessian u x) from funext (second_directional u x)]
    unfold quadratic
    fun_prop
  have hc := (smooth_integrand hu hx).sub hd.continuousOn
  apply (P.integrable.const_mul (B*R^2)).mono' (P.measurable_on hK hc)
  filter_upwards [radial_support (d := d) P.monotone P.horizon] with y hy
  rw [Real.norm_eq_abs]
  apply (symmetric_remainder hu hb hB hx ((norm_of_radial P.horizon hy).le.trans hK)).trans
  rw [sq (lengthSq y)]
  exact (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right hy.le (lengthSq_nonneg y)) hB).trans_eq (by ring)

lemma increment_integrable (P : Profile d R ρ) (hu : SmoothAround D K u)
    (hb : FourthBound D K u B) (hB : 0 ≤ B) (hx : x ∈ D) (hK : R ≤ K) :
    Integrable (increment u x) (radial d R ρ) := by
  have h := (defect_integrable P hu hb hB hx hK).add (directional_integrable P u x)
  exact h.congr (Filter.Eventually.of_forall fun y => by simp [defect])

lemma continuum_defect (P : Profile d R ρ) (hu : SmoothAround D K u)
    (hb : FourthBound D K u B) (hB : 0 ≤ B) (hx : x ∈ D) (hK : R ≤ K) :
    continuum R ρ u x - laplacian u x = ∫ y, defect u x y ∂radial d R ρ := by
  rw [continuum_eq P.horizon P.monotone P.nonnegative, ← directional_trace P u x,
    ← integral_sub (increment_integrable P hu hb hB hx hK) (directional_integrable P u x)]
  rfl

lemma cut_forward (P : Profile d R ρ) (hu : SmoothAround D K u)
    (hx : x ∈ D) (hK : R ≤ K) (hε : 0 < ε) :
    IntegrableOn (fun y => u (x+y) - u x) (tail ε) (radial d R ρ) := by
  let F (y : Site d) := u (x+y) - u x
  have hc : ContinuousOn F (Metric.closedBall 0 K) := by
    intro y hy
    rw [Metric.mem_closedBall,dist_zero_right] at hy
    have h := (hu _ hx y hy).continuousAt.comp (continuousAt_const.add continuousAt_id)
    exact (h.sub continuousAt_const).continuousWithinAt
  obtain ⟨C,hC⟩ := (isCompact_closedBall (0 : Site d) K).exists_bound_of_continuousOn hc
  apply (P.integrable.integrableOn (s := tail ε) |>.const_mul (|C| / ε^2)).mono'
    (P.measurable_on hK hc).restrict
  filter_upwards [ae_restrict_mem (tail_measurable ε),ae_restrict_of_ae (P.support hK)] with y hy hp
  have hs : ε^2 < lengthSq y := hy
  exact ((hC y hp).trans (le_abs_self C)).trans <| le_trans
    (le_of_eq (div_mul_cancel₀ |C| (sq_pos_of_pos hε).ne').symm)
    (mul_le_mul_of_nonneg_left hs.le (by positivity))

lemma smooth_cut_pair (P : Profile d R ρ) (hu : SmoothAround D K u)
    (hb : FourthBound D K u B) (hB : 0 ≤ B) (hx : x ∈ D) (hK : R ≤ K) (hε : 0 < ε) :
    cutIntegral R ρ u x ε = ∫ y in tail ε, increment u x y ∂radial d R ρ := by
  let F (y : Site d) := u (x+y) - u x
  let G (y : Site d) := u (x-y) - u x
  have he (y) : increment u x y = F y + G y := by unfold F G increment; ring
  have hF : IntegrableOn F (tail ε) (radial d R ρ) := cut_forward P hu hx hK hε
  have hG : IntegrableOn G (tail ε) (radial d R ρ) := by
    have h : IntegrableOn (increment u x) (tail ε) (radial d R ρ) :=
      (increment_integrable P hu hb hB hx hK).integrableOn
    refine (h.sub hF).congr_fun ?_ (tail_measurable ε)
    intro y _
    simp only [Pi.sub_apply, he, add_sub_cancel_left]
  have hs : (∫ y in tail ε, G y ∂radial d R ρ) = ∫ y in tail ε, F y ∂radial d R ρ := by
    rw [← integral_indicator (tail_measurable ε), ← integral_indicator (tail_measurable ε),
      ← radial_neg P.monotone ((tail ε).indicator F)]
    apply integral_congr_ae
    exact Filter.Eventually.of_forall fun y => by
      simp [Set.indicator, tail, lengthSq_neg, F, G, sub_eq_add_neg]
  rw [cut_measure P.horizon P.monotone P.nonnegative]
  simp only [he]
  rw [integral_add hF hG, hs, two_mul]

theorem smooth_principal_value (P : Profile d R ρ) (hu : SmoothAround D K u)
    (hb : FourthBound D K u B) (hB : 0 ≤ B) (hx : x ∈ D) (hK : R ≤ K) :
    Tendsto (cutIntegral R ρ u x) (𝓝[>] 0) (𝓝 (continuum R ρ u x)) := by
  rw [continuum_eq P.horizon P.monotone P.nonnegative]
  refine (tendsto_tail (increment_integrable P hu hb hB hx hK)
    (by simp [increment,two_mul])).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ε hε
  exact (smooth_cut_pair P hu hb hB hx hK (show 0 < ε from hε)).symm

lemma weighted_interpolant (P : Profile d R ρ) (hh : 0 < h)
    (u : Site d → ℝ) (x : Site d) :
    Integrable (fun y => interpolateDefect ⌈R/h⌉₊ h u x y * W y) (radial d R ρ) ∧
    (∫ y, interpolateDefect ⌈R/h⌉₊ h u x y * W y ∂radial d R ρ) =
      ∑ p : Stencil d ⌈R/h⌉₊, weights (radial d R ρ) (basis h) (offset h) p *
        defect u x (offset h p) := by
  have hp := reproduce_ae hh P.horizon (horizon_lower R hh)
    (radial_support (d := d) P.monotone P.horizon)
  have hi := basis_integrable hh P.integrable hp
  have hs (p : Stencil d ⌈R/h⌉₊) := (hi p).const_mul (divided u x (offset h p))
  simp only [interpolateDefect,Finset.sum_mul,mul_assoc]
  refine ⟨integrable_finsetSum _ (fun p _ => hs p),?_⟩
  rw [integral_finsetSum _ (fun p _ => hs p)]
  apply Finset.sum_congr rfl
  intro p _
  rw [integral_const_mul,weights,beta,divided,ratio]
  ring

lemma discrete_residual (P : Profile d R ρ) (hh : 0 < h)
    (u : Site d → ℝ) (x : Site d) :
    oneSided ⌈R/h⌉₊ R h ρ u x - laplacian u x =
      ∫ y, interpolateDefect ⌈R/h⌉₊ h u x y * W y ∂radial d R ρ := by
  rw [interpolation_integral hh P.horizon (horizon_lower R hh)
    P.monotone P.nonnegative P.moment,discrete_eq P.horizon P.monotone P.nonnegative,
    Quadrature.eval,sub_eq_add_neg,← second_trace P hh u x,
    (weighted_interpolant P hh u x).2,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro p _
  rw [← mul_add,← sub_eq_add_neg]
  rfl

def residualIntegrand (R h : ℝ) (u : Site d → ℝ) (x y : Site d) :=
  interpolateDefect ⌈R/h⌉₊ h u x y * W y - defect u x y

/-- An exact integral identity with an integrable residual for (3.2)
and the continuum operator of Section 3.2. -/
theorem consistency_integral (P : Profile d R ρ) (hu : SmoothAround D K u)
    (hb : FourthBound D K u B) (hB : 0 ≤ B) (hx : x ∈ D) (hK : R ≤ K) (hh : 0 < h) :
    Integrable (residualIntegrand R h u x) (radial d R ρ) ∧
      oneSided ⌈R/h⌉₊ R h ρ u x - continuum R ρ u x =
        ∫ y, residualIntegrand R h u x y ∂radial d R ρ := by
  have hi := (weighted_interpolant P hh u x).1
  have hd := defect_integrable P hu hb hB hx hK
  refine ⟨hi.sub hd,?_⟩
  simp only [residualIntegrand]
  rw [integral_sub hi hd,← discrete_residual P hh u x,← continuum_defect P hu hb hB hx hK]
  ring

#print axioms continuum_defect
#print axioms smooth_principal_value
#print axioms discrete_residual
#print axioms consistency_integral

end NonLocalLib.Application.S15.Cartesian
