module

public import NonLocalLib.Kernel.PhaseConstants
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Passing from tested time derivatives to an integrated balance

For each spatial test the time pairing is absolutely continuous. A single
square integrable flux represents its derivative on the gradient part
of the test space and hence controls the dual norm of that derivative.
-/

@[expose] public section
noncomputable section

namespace NonLocalLib.Kernel.ConservedPhase

open MeasureTheory Filter Topology Metric Set
open scoped ENNReal NNReal RealInnerProductSpace Classical

open Function

open NonLocalLib.Kernel.DissipativePrimitive

variable {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {G : Type*} [NormedAddCommGroup G] [InnerProductSpace ℝ G]

def StateL2 (T : ℝ) (c : Curve μ G) : Prop :=
  MemLp c.u 2 (time T) ∧ MemLp c.du 2 (time T) ∧ MemLp c.m 2 (time T) ∧
    MemLp c.dm 2 (time T) ∧ MemLp c.q 2 (time T)

def Tested (A : Grad μ G) (T : ℝ) (c : Curve μ G) : Prop :=
  ∀ v p, A.test v p →
    AbsolutelyContinuousOnInterval (fun t => ⟪c.u t,v⟫) 0 T ∧
    ∀ᵐ t ∂time T, deriv (fun s => ⟪c.u s,v⟫) t = -⟪p,c.dm t⟫

structure Weak (A : Grad μ G) (K : X → X → ℝ) (γ : ℝ → ℝ → Prop)
    (T : ℝ) (c : Curve μ G) : Prop where
  trace : ContinuousOn c.u (Icc 0 T)
  space : StateL2 T c
  law : ∀ᵐ t ∂time T, A.test (c.u t) (c.du t) ∧ A.test (c.m t) (c.dm t) ∧
    Chemical A K γ (c.u t) (c.m t) (c.q t)
  pde : Tested A T c

variable {A : Grad μ G} {K : X → X → ℝ} {γ : ℝ → ℝ → Prop}
    {T : ℝ} {c : Curve μ G}

theorem Tested.balance [CompleteSpace G] (h : Tested A T c) (hT : 0 ≤ T)
    (hi : IntegrableOn c.dm (Icc 0 T)) : ∀ t ∈ Icc 0 T, ∀ v p, A.test v p →
    ⟪c.u t-c.u 0,v⟫ = -⟪accum c.dm t,p⟫ := by
  intro t ht v p hv
  obtain ⟨ha,hd⟩ := h v p hv
  have hs : Ioc 0 t ⊆ Icc 0 T := Ioc_subset_Icc_self.trans (Icc_subset_Icc_right ht.2)
  have hh : AbsolutelyContinuousOnInterval (fun t => ⟪c.u t,v⟫) 0 t := ha.mono (uIcc_subset_uIcc left_mem_uIcc (by rwa [uIcc_of_le hT]))
  rw [inner_sub_left,← hh.integral_deriv_eq_sub,accum,intervalIntegral.integral_of_le ht.1,
    intervalIntegral.integral_of_le ht.1,integral_congr_ae
      (ae_restrict_of_ae_restrict_of_subset hs hd),integral_neg,
    integral_inner (hi.mono_set hs) p,real_inner_comm]

theorem Weak.integrated [CompleteSpace G] (h : Weak A K γ T c) (hT : 0 ≤ T) :
    Evolution A K γ T c := by
  have hi : IntegrableOn c.dm (Icc 0 T) :=
    h.space.2.2.2.1.integrable (by norm_num)
  refine ⟨h.trace,(intervalIntegrable_iff_integrableOn_Ioc_of_le hT).mpr
    (hi.mono_set Ioc_subset_Icc_self),h.law,h.pde.balance hT hi⟩

variable [IsFiniteMeasure μ]

theorem flat_weak (hA : ∀ r, A.test (Const μ r) 0) (K : X → X → ℝ)
    (T : ℝ) {r s : ℝ} (h : γ r s) : Weak A K γ T (flat μ G r s) := by
  refine ⟨continuousOn_const,⟨memLp_const _,memLp_const _,memLp_const _,
    memLp_const _,memLp_const _⟩,(stationary hA K T h).space,?_⟩
  intro v p _
  constructor
  · change AbsolutelyContinuousOnInterval (fun _ : ℝ => ⟪Const μ r,v⟫) 0 T
    exact (LipschitzWith.const ⟪Const μ r,v⟫).lipschitzOnWith.absolutelyContinuousOnInterval
  exact ae_of_all _ fun _ => by simp [flat]

end NonLocalLib.Kernel.ConservedPhase
