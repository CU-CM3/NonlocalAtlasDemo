module

public import NonLocalLib.Application.I6FifthDerivative
public import NonLocalLib.Application.I6FifthSmoothLift
public import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The completed H¹ gradient is uniquely determined by its value
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.I6.Graded.Fifth
open MeasureTheory Filter Topology Set Metric
open scoped ENNReal NNReal RealInnerProductSpace
open H7Continue Reference
variable {d N : ℕ} {h C A ρ : ℝ}
    {ι σ : Type*} [Fintype ι] [DecidableEq ι]
    {T : Board d h C N ι σ}

open scoped ContDiff

theorem test_zero (z : Lp ℝ 2 (baseVol T))
    (ht : ∀ f : Field d, tsupport f.u ⊆ interior (body T) → ⟪z,readField T f.cont⟫ = 0) :
    z = 0 := by
  have hi : Integrable (⇑z) (baseVol T) := (Lp.memLp z).integrable (by norm_num)
  have he : ∀ᵐ x ∂baseVol T, x ∈ interior (body T) → z x = 0 := by
    apply isOpen_interior.ae_eq_zero_of_integral_contDiff_smul_eq_zero
      hi.integrableOn.locallyIntegrableOn
    intro g hg _ hs
    have hg' : ContDiff ℝ (1+1) g := hg.of_le (by decide)
    have hz := ht (fullField hg') hs
    rw [L2.inner_def] at hz
    apply Eq.trans _ hz
    apply integral_congr_ae
    filter_upwards [read_ae T (fullField hg').cont] with x hx
    rw [Real.inner_apply,hx,smul_eq_mul]
    exact mul_comm _ _
  have ho : ∀ᵐ x ∂baseVol T, x ∈ interior (body T) := by
    rw [baseVol_open]
    exact ae_restrict_mem isOpen_interior.measurableSet
  apply Lp.ext
  filter_upwards [he,ho,Lp.coeFn_zero ℝ 2 (baseVol T)] with x hx ho' hz
  exact (hx ho').trans hz.symm

theorem no_gradient (u : HOne T) (hu : values T u = 0) :
    gradients T u = 0 := by
  have h₀ (e : Plane d) : component T e u = 0 := by
    apply test_zero
    intro f hf
    rw [first_weak f hf e u,hu,inner_zero_left,neg_zero]
  have h₁ (i : Fin d) : ∀ᵐ x ∂baseVol T, ⟪frame d i,gradients T u x⟫ = 0 := by
    have h := component_ae (frame d i) u
    rw [h₀] at h
    filter_upwards [h,Lp.coeFn_zero ℝ 2 (baseVol T)] with x hx hz
    exact hx.symm.trans hz
  apply Lp.ext
  filter_upwards [ae_all_iff.mpr h₁,Lp.coeFn_zero (Plane d) 2 (baseVol T)] with x hx hz
  rw [hz,Pi.zero_apply]
  apply (frame d).repr.injective
  ext i
  rw [OrthonormalBasis.repr_apply_apply,hx,map_zero]
  rfl

theorem value_injective (T : Board d h C N ι σ) : Function.Injective (values T) := by
  intro u v huv
  have h : values T (u-v) = 0 := by rw [map_sub,huv,sub_self]
  have hn := ordinary_norm (u-v)
  rw [h,no_gradient _ h] at hn
  have hz : ‖u-v‖^2 = 0 := by simpa using hn
  exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hz))

#print axioms value_injective

end NonLocalLib.Application.I6.Graded.Fifth
