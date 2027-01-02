module

public import NonLocalLib.Application.P2VolumeChange
public import NonLocalLib.Application.P2BodyTorque
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# P2 — moment balance of the added angular law

Each opposite pair has cancelling moments. Inversion preserves the
horizon measure, so the integral vanishes. On the twisted state the
stored energy is strictly positive despite all lengths being fixed.
-/

@[expose] public section
noncomputable section

namespace NonLocalLib.Application.P2.Constitutive

open MeasureTheory Filter Topology Metric Set
open scoped ENNReal NNReal RealInnerProductSpace Classical

open NonLocalLib.Kernel NonLocalLib.Kernel.EdgeKernel
open NonLocalLib.Application.P2Isotropy

open UpperTwist

variable {δ : ℝ} {Y : Vec3 → Vec3}

theorem cross_swap (x y : Vec3) : crossLeft y x = -crossLeft x y := by
  have he := crossLeft_self (x-y)
  rw [crossLeft_sub,map_sub,map_sub,crossLeft_self,crossLeft_self,sub_zero] at he
  exact (sub_eq_zero.mp he).symm.trans (zero_sub _)

theorem moment_odd (Y : Vec3 → Vec3) (x : Vec3) :
    crossLeft (Y (-x)) (paired Y (-x)) = -crossLeft (Y x) (paired Y x) := by
  rw [paired,paired,neg_neg,map_add,map_add,crossLeft_self,crossLeft_self,zero_add,zero_add]
  exact cross_swap _ _

theorem paired_moment (δ : ℝ) (hy : Continuous Y) :
    Regular δ (fun x => crossLeft (Y x) (paired Y x)) ∧
    (∫ x, crossLeft (Y x) (paired Y x) ∂bonds δ) = 0 := by
  have ht : Continuous (paired Y) := hy.add (hy.comp continuous_neg)
  have hv : Continuous (fun x => Body.crossMap (Y x) (paired Y x)) := by fun_prop
  refine ⟨regular δ hv.continuousOn,?_⟩
  let f x := crossLeft (Y x) (paired Y x)
  let Q : Vec3 ≃ₗᵢ[ℝ] Vec3 := LinearIsometryEquiv.neg ℝ
  have he : (fun x => f (Q x)) = fun x => -f x := funext (moment_odd Y)
  have hi := (Solid.rotate_measure δ Q).integral_comp Q.toHomeomorph.measurableEmbedding f
  rw [he,integral_neg] at hi
  change (∫ x, f x ∂bonds δ) = 0
  ext i
  have heq := congrArg (fun v : Vec3 => v i) hi
  rw [PiLp.neg_apply] at heq
  rw [PiLp.zero_apply]
  linarith only [heq]

theorem twist_energy (hd : 0 < δ) : 0 < bending δ twist := by
  have h : Continuous (paired twist) := twist_continuous.add (twist_continuous.comp continuous_neg)
  have hi : Integrable (fun x => ‖paired twist x‖^2) (bonds δ) :=
    (memLp_two_iff_integrable_sq_norm (regular δ h.continuousOn).2.1.aestronglyMeasurable).mp
      (regular δ h.continuousOn).2.2.2
  refine div_pos ?_ (by norm_num : (0:ℝ) < 4)
  change 0 < (∫ x, ‖paired twist x‖^2 ∂bonds δ)
  rw [integral_pos_iff_support_of_nonneg (fun x => sq_nonneg _) hi,
    bonds,Measure.restrict_apply' measurableSet_ball]
  exact lt_of_lt_of_le (below_pos hd).2 (measure_mono fun x hx =>
    ⟨(sq_pos_of_pos (norm_pos_iff.mpr hx.2)).ne',hx.1.1⟩)

#print axioms paired_moment
#print axioms twist_energy

end NonLocalLib.Application.P2.Constitutive
