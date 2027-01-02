module

public import NonLocalLib.Application.B7FlowTrace
public import NonLocalLib.Application.B7FlowEvolution
public import NonLocalLib.Application.B7FlowFactor
public import NonLocalLib.Kernel.MintyStepStair
public import NonLocalLib.Kernel.AscendingContract
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# E8 · Pointwise convex constraints in the time space
-/

@[expose] public section
noncomputable section

namespace NonLocalLib.Application.E8.Paths

open MeasureTheory Filter Topology Metric Set
open scoped ENNReal NNReal RealInnerProductSpace Classical

open NonLocalLib.Application.B7.Flow
open NonLocalLib.Kernel NonLocalLib.Kernel.MintyStep

variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
    {F : X → X} {L : ℝ≥0} {K T : ℝ} {S : Set X} {x y : X}

def tube (T : ℝ) (S : Set X) : Set (Paths T X) := {u | ∀ᵐ t ∂clock T, u t ∈ S}

omit [InnerProductSpace ℝ X] [CompleteSpace X] in
theorem closed (T : ℝ) (hc : IsClosed S) : IsClosed (tube T S) := by
  apply IsSeqClosed.isClosed
  intro u w hu ht
  obtain ⟨σ,_,hs⟩ := (tendstoInMeasure_of_tendsto_Lp ht).exists_seq_tendsto_ae
  have hf : ∀ᵐ t ∂clock T, ∀ n, u n t ∈ S := ae_all_iff.mpr hu
  filter_upwards [hs,hf] with t ht' h
  exact hc.mem_of_tendsto ht' (.of_forall fun _ => h _)

omit [CompleteSpace X] in
theorem convex (T : ℝ) (hv : Convex ℝ S) : Convex ℝ (tube T S) := by
  intro u hu w hw a b ha hb he
  change ∀ᵐ t ∂clock T, (a • u+b • w : Paths T X) t ∈ S
  filter_upwards [hu,hw,Lp.coeFn_add (a • u) (b • w),Lp.coeFn_smul a u,Lp.coeFn_smul b w]
    with t h₁ h₂ h₃ h₄ h₅
  rw [h₃,Pi.add_apply,h₄,h₅,Pi.smul_apply,Pi.smul_apply]
  exact hv h₁ h₂ ha hb he

omit [CompleteSpace X] in
theorem order_lift {Y : Type*} [MeasurableSpace Y] {μ : Measure Y}
    (hF : Ordered F) (hl : LipschitzWith L F) (h₀ : F 0 = 0) :
    Ordered (hl.compLp h₀ : Lp X 2 μ → Lp X 2 μ) := by
  intro u w
  rw [L2.inner_def]
  apply integral_nonneg_of_ae
  filter_upwards [Lp.coeFn_sub u w,Lp.coeFn_sub (hl.compLp h₀ u) (hl.compLp h₀ w),
    hl.coeFn_compLp h₀ u,hl.coeFn_compLp h₀ w] with t h₁ h₂ h₃ h₄
  rw [h₁,h₂,Pi.sub_apply,Pi.sub_apply,h₃,h₄]
  exact hF _ _

end NonLocalLib.Application.E8.Paths
