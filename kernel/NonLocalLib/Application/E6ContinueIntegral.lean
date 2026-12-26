module

public import NonLocalLib.Application.E6ContinueEntropy
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# E6 · The integral entropy on L¹

The approximation is a contraction as a function of its evolving
argument and converges to the L¹ distance. The supporting slope is
the clipped pressure difference used in the spatial test identity.
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.E6Continue
open MeasureTheory Filter Topology Real Set
open E6Mild E6MildTests E6StepMoment E5Tests
open NonLocalLib.Kernel ImplicitFlow ContractiveExtension
open scoped NNReal ENNReal RealInnerProductSpace


namespace Entropy

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} {κ : Measure (X × X)}
    {m δ r : ℝ}

open E6Dissipation

theorem value_meas (hm : 0 < m) (δ : ℝ) :
    Measurable (fun z : ℝ × ℝ => value m δ z.1 z.2) := by
  let W := fun z : ℝ × ℝ => slope m δ z.1 z.2
  have hw : Measurable W := ((sign_cts δ).comp
    (((pcontinuous hm).comp continuous_snd).sub ((pcontinuous hm).comp continuous_fst))).measurable
  let P := primitive 0 (fun _ : ℝ => 0) W
  have hp : Measurable P := primitive_meas measurable_const hw _
  have he : (fun z : ℝ × ℝ => value m δ z.1 z.2) = fun z : ℝ × ℝ => P z-P (z.1,z.1) := by
    funext z
    have hi := (slope_cts hm δ z.1).intervalIntegrable (μ := volume)
    have h := intervalIntegral.integral_add_adjacent_intervals (hi 0 z.1) (hi z.1 z.2)
    simp only [P,primitive,W,value,zero_add]
    linarith only [h]
  rw [he]
  exact hp.sub (hp.comp (measurable_fst.prodMk measurable_fst))

def phi (m δ : ℝ) (v u : Lp ℝ 1 μ) := ∫ x, value m δ (v x) (u x) ∂μ

theorem diff_int (u v : Lp ℝ 1 μ) : Integrable (fun x => |u x-v x|) μ :=
  ((L1.integrable_coeFn u).sub (L1.integrable_coeFn v)).abs

theorem diff_eq (u v : Lp ℝ 1 μ) : (∫ x, |u x-v x| ∂μ) = dist u v := by
  rw [dist_eq_norm,L1.norm_eq_integral_norm]
  apply integral_congr_ae
  filter_upwards [Lp.coeFn_sub u v] with x hx
  rw [hx,Pi.sub_apply,Real.norm_eq_abs]

theorem value_bound (hm : 0 < m) (δ v u : ℝ) :
    ‖value m δ v u‖ ≤ |u-v| := by
  have h := value_lip hm δ v u v
  rwa [value_zero,sub_zero,← Real.norm_eq_abs] at h

theorem value_int (hm : 0 < m) (δ : ℝ) (v u : Lp ℝ 1 μ) :
    Integrable (fun x => value m δ (v x) (u x)) μ :=
  (diff_int u v).mono' ((value_meas hm δ).comp
    ((Lp.stronglyMeasurable v).measurable.prodMk (Lp.stronglyMeasurable u).measurable)).aestronglyMeasurable
    (Eventually.of_forall fun _ => value_bound hm _ _ _)

theorem phi_limit (hm : 0 < m) (v u : Lp ℝ 1 μ) :
    Tendsto (fun n => phi m (ε n) v u) atTop (𝓝 (dist u v)) := by
  rw [← diff_eq]
  exact tendsto_integral_of_dominated_convergence _ (fun n => (value_int hm (ε n) v u).aestronglyMeasurable)
    (diff_int u v) (fun _ => Eventually.of_forall fun _ => value_bound hm _ _ _)
    (Eventually.of_forall fun _ => value_limit hm _ _)

theorem phi_bound (hm : 0 < m) (δ : ℝ) (v u : Lp ℝ 1 μ) :
    ‖phi m δ v u‖ ≤ dist u v := by
  rw [← diff_eq]
  exact (norm_integral_le_integral_norm _).trans
    (integral_mono (value_int hm δ v u).norm (diff_int u v) fun _ => value_bound hm _ _ _)

theorem phi_continuous (hm : 0 < m) (δ : ℝ) (v : Lp ℝ 1 μ) :
    Continuous (phi m δ v) := by
  apply LipschitzWith.continuous (K := 1)
  apply LipschitzWith.of_dist_le_mul
  intro u y
  rw [NNReal.coe_one,one_mul,← diff_eq,dist_eq_norm,phi,phi,
    ← integral_sub (value_int hm δ v u) (value_int hm δ v y)]
  apply (norm_integral_le_integral_norm _).trans
  apply integral_mono ((value_int hm δ v u).sub' (value_int hm δ v y)).norm (diff_int u y)
  intro x
  simp only [Real.norm_eq_abs]
  exact value_lip hm _ _ _ _

def test (m δ : ℝ) (v u : Lp ℝ 1 μ) (x : X) := slope m δ (v x) (u x)

theorem bound (hm : 0 < m) (δ : ℝ) (v u : Lp ℝ 1 μ) :
    E6TimePairing.Bounded (test m δ v u) 1 :=
  ⟨(sign_cts δ).measurable.comp
    (((pcontinuous hm).measurable.comp (Lp.stronglyMeasurable u).measurable).sub
      ((pcontinuous hm).measurable.comp (Lp.stronglyMeasurable v).measurable)),
    fun _ => sign_bound _ _⟩

theorem support_integral (hm : 0 < m) (hδ : 0 < δ) (v u y : Lp ℝ 1 μ) :
    phi m δ v u-phi m δ v y ≤
      E5Tests.dual μ u (test m δ v u) - E5Tests.dual μ y (test m δ v u) := by
  have hb := bound hm δ v u
  rw [phi,phi,E5Tests.dual,E5Tests.dual,
    ← integral_sub (value_int hm δ v u) (value_int hm δ v y),
    ← integral_sub (hb.finite u) (hb.finite y)]
  apply integral_mono ((value_int hm δ v u).sub' (value_int hm δ v y))
    ((hb.finite u).sub' (hb.finite y))
  intro x
  simp only [← sub_mul]
  exact support hm hδ _ _ _

#print axioms phi_continuous
#print axioms support_integral

end Entropy

end NonLocalLib.Application.E6Continue
