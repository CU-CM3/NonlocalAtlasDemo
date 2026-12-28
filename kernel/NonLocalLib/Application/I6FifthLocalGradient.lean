module

public import NonLocalLib.Application.I6FifthUnique
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Locality of the gradient in the ordinary H¹ realization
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
variable {s : Set (Plane d)}

theorem local_weak_zero (z : Lp ℝ 2 (baseVol T)) (hs : IsOpen s)
    (ht : ∀ f : Field d, tsupport f.u ⊆ s → ⟪z,readField T f.cont⟫ = 0) :
    ∀ᵐ x ∂baseVol T, x ∈ s → z x = 0 := by
  have hi : Integrable (⇑z) (baseVol T) := (Lp.memLp z).integrable (by norm_num)
  apply hs.ae_eq_zero_of_integral_contDiff_smul_eq_zero hi.integrableOn.locallyIntegrableOn
  intro g hg _ ht'
  have hg' : ContDiff ℝ (1+1) g := hg.of_le (by decide)
  have hz := ht (fullField hg') ht'
  rw [L2.inner_def] at hz
  apply Eq.trans _ hz
  apply integral_congr_ae
  filter_upwards [read_ae T (fullField hg').cont] with x hx
  rw [Real.inner_apply,hx,smul_eq_mul]
  exact mul_comm _ _

theorem local_vanish (u : HOne T) (hs : IsOpen s) (hb : s ⊆ interior (body T))
    (hu : ∀ᵐ x ∂baseVol T, x ∈ s → values T u x = 0) :
    ∀ᵐ x ∂baseVol T, x ∈ s → gradients T u x = 0 := by
  have h₀ (e : Plane d) : ∀ᵐ x ∂baseVol T, x ∈ s → component T e u x = 0 := by
    apply local_weak_zero _ hs
    intro f hf
    rw [first_weak f (hf.trans hb),neg_eq_zero,L2.inner_def]
    apply integral_eq_zero_of_ae
    filter_upwards [hu,read_ae T (slope_cont f e)] with x hx h'
    rw [h']
    by_cases ht : x ∈ s
    · rw [hx ht,inner_zero_left,Pi.zero_apply]
    rw [← first_dir,fderiv_of_notMem_tsupport ℝ (show x ∉ tsupport f.u from fun h => ht (hf h))]
    simp
  have h₁ (i : Fin d) : ∀ᵐ x ∂baseVol T, x ∈ s → ⟪frame d i,gradients T u x⟫ = 0 := by
    filter_upwards [component_ae (frame d i) u,h₀ (frame d i)] with x hx hz
    exact fun h => hx.symm.trans (hz h)
  filter_upwards [ae_all_iff.mpr h₁] with x hx
  intro ht
  apply (frame d).repr.injective
  ext i
  rw [OrthonormalBasis.repr_apply_apply,hx i ht,map_zero]
  rfl

theorem local_grad (u w : HOne T) (hs : IsOpen s) (hb : s ⊆ interior (body T))
    (hu : ∀ᵐ x ∂baseVol T, x ∈ s → values T u x = values T w x) :
    ∀ᵐ x ∂baseVol T, x ∈ s → gradients T u x = gradients T w x := by
  have hv : ∀ᵐ x ∂baseVol T, x ∈ s → values T (u-w) x = 0 := by
    rw [map_sub]
    filter_upwards [hu,Lp.coeFn_sub (values T u) (values T w)] with x hx he
    intro ht
    rw [he,Pi.sub_apply,hx ht,sub_self]
  have h := local_vanish (u-w) hs hb hv
  rw [map_sub] at h
  filter_upwards [h,Lp.coeFn_sub (gradients T u) (gradients T w)] with x hx he
  intro ht
  exact sub_eq_zero.mp (he.symm.trans (hx ht))

#print axioms local_grad

end NonLocalLib.Application.I6.Graded.Fifth
