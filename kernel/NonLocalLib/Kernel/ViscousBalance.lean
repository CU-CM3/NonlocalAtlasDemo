module

public import NonLocalLib.Kernel.PhaseBalance
public import NonLocalLib.Kernel.ViscousPrimitive
public import NonLocalLib.Kernel.PhaseBondLaw
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Integrated comparison for viscous and pure conserved systems

The flux is tested on the gradient domain. The chemical law may have a
different domain. Absolute continuity in spatial L² is requested only
for positive viscosity. The variable v is immaterial at zero viscosity.
-/

@[expose] public section
noncomputable section

namespace NonLocalLib.Kernel.ViscousPhase

open MeasureTheory Filter Topology Metric Set
open scoped ENNReal NNReal RealInnerProductSpace Classical

open Function

open NonLocalLib.Kernel ConservedPhase DissipativePrimitive

variable {X : Type*} [MeasurableSpace X] {μ : Measure X}

variable {G : Type*} [NormedAddCommGroup G] [InnerProductSpace ℝ G]

structure Flow (A : Grad μ G) (B : H μ → H μ → Prop) (γ : ℝ → ℝ → Prop)
    (τ T : ℝ) (c : Curve μ G) (v : ℝ → H μ) : Prop where
  trace : ContinuousOn c.u (Icc 0 T)
  flux : MemLp c.dm 2 (time T)
  tested : Tested A T c
  space : ∀ᵐ t ∂time T, A.test (c.m t) (c.dm t) ∧ selection γ (c.u t) (c.q t) ∧
    B (c.u t) (c.m t - c.q t - τ • v t)
  rate : 0 < τ → AbsolutelyContinuousOnInterval c.u 0 T ∧
    ∀ᵐ t ∂time T, HasDerivAt c.u (v t) t

variable {A : Grad μ G} {B : H μ → H μ → Prop} {γ : ℝ → ℝ → Prop}
    {τ T : ℝ} {a b : Curve μ G} {v w : ℝ → H μ}

theorem Flow.integrable (h : Flow A B γ τ T a v) : IntegrableOn a.dm (Icc 0 T) :=
  h.flux.integrable (by norm_num)

theorem Flow.interval (h : Flow A B γ τ T a v) (ht : 0 ≤ T) :
    IntervalIntegrable a.dm volume 0 T :=
  (intervalIntegrable_iff_integrableOn_Ioc_of_le ht).mpr
    (h.integrable.mono_set Ioc_subset_Icc_self)

variable [CompleteSpace G]

theorem balance (ht : 0 ≤ T) (ha : Flow A B γ τ T a v) (hb : Flow A B γ τ T b w)
    (h₀ : a.u 0 = b.u 0) {t : ℝ} (h : t ∈ Icc 0 T) {z : H μ} {p : G} (hz : A.test z p) :
    ⟪a.u t-b.u t,z⟫ = -⟪accum (a.dm-b.dm) t,p⟫ := by
  have e₁ := ha.tested.balance ht ha.integrable t h _ _ hz
  have e₂ := hb.tested.balance ht hb.integrable t h _ _ hz
  rw [DissipativePrimitive.sub ht (ha.interval ht) (hb.interval ht) h]
  rw [h₀] at e₁
  simp only [inner_sub_left] at e₁ e₂ ⊢
  linarith

theorem dissipative (ht : 0 ≤ T) (hB : MonotoneLaw B) (hγ : Nondecreasing γ)
    (ha : Flow A B γ τ T a v) (hb : Flow A B γ τ T b w) (h₀ : a.u 0 = b.u 0) :
    ∀ᵐ t ∂time T, ⟪accum (a.dm-b.dm) t,(a.dm-b.dm) t⟫ +
      τ * ⟪(a.u-b.u) t,(v-w) t⟫ ≤ 0 := by
  filter_upwards [ha.space,hb.space,show ∀ᵐ t ∂time T, t ∈ Icc 0 T from
    ae_restrict_mem measurableSet_Icc] with t e₁ e₂ h
  have hm := balance ht ha hb h₀ h (A.sub e₁.1 e₂.1)
  have hs := selection_mono hγ e₁.2.1 e₂.2.1
  have hp := hB e₁.2.2 e₂.2.2
  rw [real_inner_comm] at hm
  simp only [Pi.sub_apply]
  rw [real_inner_comm (v t-w t)]
  simp only [inner_sub_left,real_inner_smul_left] at hm hs hp ⊢
  linarith

end NonLocalLib.Kernel.ViscousPhase
