module
public import NonLocalLib.Kernel.SliceField
public import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
public import Mathlib.Analysis.InnerProductSpace.Projection.Submodule
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Smooth interior test vectors in the displacement space
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Kernel.TimeProbes
open MeasureTheory Filter Topology Set Metric
open scoped ENNReal NNReal RealInnerProductSpace
open NonLocalLib.Kernel.SliceLimit
variable {d : ℕ} {U : Set (Body d)}
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

def innerTests (U : Set (Body d)) (V : Type*) [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] : Submodule ℝ (SliceField U V) where
  carrier := {v | ∃ φ : Body d → V, ContDiff ℝ 1 φ ∧ HasCompactSupport φ ∧
    tsupport φ ⊆ U ∧ ⇑v =ᵐ[volume.restrict U] φ}
  zero_mem' := ⟨0,contDiff_const,HasCompactSupport.zero,by simp,Lp.coeFn_zero V 2 _⟩
  add_mem' := by
    rintro u v ⟨φ,hφ,hk,hs,hv⟩ ⟨ψ,hψ,hk',hs',hv'⟩
    refine ⟨fun x => φ x + ψ x,hφ.add hψ,hk.add hk',
      (tsupport_add _ _).trans (union_subset hs hs'),?_⟩
    filter_upwards [Lp.coeFn_add u v,hv,hv'] with x hx h₁ h₂
    rw [hx,Pi.add_apply,h₁,h₂]
  smul_mem' := by
    rintro c v ⟨φ,hφ,hk,hs,hv⟩
    have ht : tsupport (fun x => c • φ x) ⊆ tsupport φ :=
      tsupport_smul_subset_right (fun _ => c) φ
    refine ⟨fun x => c • φ x,contDiff_const.smul hφ,
      hk.of_isClosed_subset (isClosed_tsupport _) ht,ht.trans hs,?_⟩
    filter_upwards [Lp.coeFn_smul c v,hv] with x hx h₁
    rw [hx,Pi.smul_apply,h₁]



theorem interior_vector (U : Set (Body d)) (e : V) {φ : Body d → ℝ}
    (hφ : ContDiff ℝ 1 φ) (hk : HasCompactSupport φ) (hs : tsupport φ ⊆ U) :
    ∃ u ∈ innerTests U V, ⇑u =ᵐ[volume.restrict U] (fun x => φ x • e) := by
  have h : ContDiff ℝ 1 (fun x => φ x • e) := hφ.smul contDiff_const
  have hk' : HasCompactSupport (fun x => φ x • e) :=
    hk.of_isClosed_subset (isClosed_tsupport _) (tsupport_smul_subset_left φ (fun _ => e))
  obtain ⟨M,hM⟩ := hk'.exists_bound_of_continuous h.continuous
  have hm : MemLp (fun x => φ x • e) 2 (volume.restrict U) :=
    hk'.memLp_of_bound h.continuous.aestronglyMeasurable M (.of_forall hM)
  exact ⟨hm.toLp _,⟨_,h,hk',(tsupport_smul_subset_left φ (fun _ => e)).trans hs,
    hm.coeFn_toLp⟩,hm.coeFn_toLp⟩

#print axioms interior_vector

end NonLocalLib.Kernel.TimeProbes
