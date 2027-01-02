module

public import NonLocalLib.Kernel.AscendingNecessary
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Integral.Prod
public import NonLocalLib.Kernel.JumpFormBasic
public import NonLocalLib.Kernel.JumpSpace
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# The closed subspace enforcing the exterior constraint
-/

@[expose] public section
noncomputable section

namespace NonLocalLib.Kernel.JumpForm

open MeasureTheory Filter Topology Metric Set
open scoped ENNReal NNReal RealInnerProductSpace Classical

variable {X : Type*} [MeasurableSpace X] {μ : Measure X}

variable {k : X × X → ℝ} {Ω : Set X} {u v : Space μ}

def off (μ : Measure X) (Ω : Set X) : Submodule ℝ (Space μ) where
  carrier := {u | ∀ᵐ x ∂μ, x ∉ Ω → u x = 0}
  zero_mem' := by
    filter_upwards [Lp.coeFn_zero ℝ 2 μ] with x hx _
    exact hx
  add_mem' := by
    intro u v hu hv
    change ∀ᵐ x ∂μ, x ∉ Ω → (u+v : Space μ) x = 0
    filter_upwards [hu,hv,Lp.coeFn_add u v] with x hx hy he h
    rw [he,Pi.add_apply,hx h,hy h,zero_add]
  smul_mem' := by
    intro c u hu
    change ∀ᵐ x ∂μ, x ∉ Ω → (c • u : Space μ) x = 0
    filter_upwards [hu,Lp.coeFn_smul c u] with x hx he h
    simp [he,hx h]

theorem off_closed (μ : Measure X) (Ω : Set X) : IsClosed (off μ Ω : Set (Space μ)) := by
  apply IsSeqClosed.isClosed
  intro u x hu ht
  obtain ⟨s,_,hs⟩ := (tendstoInMeasure_of_tendsto_Lp ht).exists_seq_tendsto_ae
  have h₀ : ∀ᵐ y ∂μ, ∀ i, y ∉ Ω → u i y = 0 := ae_all_iff.mpr hu
  filter_upwards [hs,h₀] with y hy hy₀ h
  exact tendsto_nhds_unique hy
    (tendsto_const_nhds.congr' (.of_forall fun i => (hy₀ (s i) h).symm))

def graph (μ : Measure X) (Ω : Set X) (k : X × X → ℝ) :
    Submodule ℝ (JumpSpace.Ambient μ ℝ) :=
  JumpSpace.graph μ (fun z => Real.sqrt (k z)) ⊓
    (off μ Ω).comap (WithLp.fstL 2 ℝ (Space μ) (Space (μ.prod μ))).toLinearMap

theorem graph_closed (μ : Measure X) (Ω : Set X) (k : X × X → ℝ) :
    IsClosed (graph μ Ω k : Set (JumpSpace.Ambient μ ℝ)) :=
  (JumpSpace.graph_closed _ _).inter ((off_closed μ Ω).preimage
    (WithLp.fstL 2 ℝ (Space μ) (Space (μ.prod μ))).continuous)

end NonLocalLib.Kernel.JumpForm
