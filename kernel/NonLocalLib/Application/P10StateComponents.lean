module

public import NonLocalLib.Application.P10StateAlgebra
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Vector-valued displacements and their dual tests
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.P10.Periodic.State
open MeasureTheory Filter Topology Set Metric
open scoped ENNReal NNReal RealInnerProductSpace

variable {V U Z : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup U] [NormedSpace ℝ U] [NormedAddCommGroup Z] [NormedSpace ℝ Z]

variable {V' U' Z' : Type*} [NormedAddCommGroup V'] [NormedSpace ℝ V']
  [NormedAddCommGroup U'] [NormedSpace ℝ U'] [NormedAddCommGroup Z'] [NormedSpace ℝ Z']

variable {I : Type*} [Fintype I]
    {R : Bridge U V Z} {T : Bridge U' V' Z'} {D : Pairing R T}


/-- The finite component realization has an equivalent norm to vector Lᵖ. -/
def component (I : Type*) [Fintype I] (F : U →L[ℝ] V) : (I → U) →L[ℝ] (I → V) :=
  ContinuousLinearMap.pi fun i => F.comp (ContinuousLinearMap.proj i)

theorem component_apply (F : U →L[ℝ] V) (x : I → U) (i : I) :
    component I F x i = F (x i) := rfl

omit [NormedSpace ℝ V] in
theorem norm_component (x : I → V) : ‖fun i => ‖x i‖‖ = ‖x‖ := by
  apply le_antisymm
  · apply (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr
    intro i
    simpa using norm_le_pi_norm x i
  · apply (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr
    intro i
    simpa using norm_le_pi_norm (fun j => ‖x j‖) i

def Bridge.vector (R : Bridge U V Z) (I : Type*) [Fintype I] :
    Bridge (I → U) (I → V) (I → Z) where
  sample n := component I (R.sample n)
  contract n := by
    apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
    intro v
    rw [one_mul]
    exact (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun i =>
      (R.le n (v i)).trans (norm_le_pi_norm v i)
  embed := component I R.embed
  dense := DenseRange.piMap (f := fun _ : I => ⇑R.embed) (fun _ => R.dense)
  limit u := by
    have ht : Tendsto (fun n i => ‖component I (R.sample n) u i‖) atTop
        (𝓝 (fun i => ‖component I R.embed u i‖)) :=
      tendsto_pi_nhds.mpr fun i => R.limit (u i)
    simpa only [norm_component] using ht.norm

theorem clm_sum (f : I → U →L[ℝ] V) (x : U) :
    (∑ i, f i) x = ∑ i, f i x :=
  map_sum (ContinuousLinearMap.apply ℝ V x) f Finset.univ

def dots (I : Type*) [Fintype I] (B : V →L[ℝ] V' →L[ℝ] ℝ) :
    (I → V) →L[ℝ] (I → V') →L[ℝ] ℝ :=
  ∑ i : I, (((B.comp (ContinuousLinearMap.proj i)).flip).comp
    (ContinuousLinearMap.proj i)).flip

theorem dots_apply (B : V →L[ℝ] V' →L[ℝ] ℝ) (v : I → V) (z : I → V') :
    dots I B v z = ∑ i, B (v i) (z i) := by
  rw [dots,clm_sum,clm_sum]
  rfl

def Pairing.vector (D : Pairing R T) (I : Type*) [Fintype I] :
    Pairing (R.vector I) (T.vector I) where
  bulk := dots I D.bulk
  limit := dots I D.limit
  onSamples := by
    intro u z
    simp_rw [dots_apply]
    exact tendsto_finsetSum _ (fun i _ => D.onSamples (u i) (z i))

def mat (A : I → I → V →L[ℝ] V) : (I → V) →L[ℝ] (I → V) :=
  ContinuousLinearMap.pi fun i => ∑ j, (A i j).comp (ContinuousLinearMap.proj j)

theorem mat_apply (A : I → I → V →L[ℝ] V) (v : I → V) (i : I) :
    mat A v i = ∑ j, A i j (v j) := by
  rw [mat,ContinuousLinearMap.pi_apply,clm_sum]
  rfl

end NonLocalLib.Application.P10.Periodic.State
