module

public import NonLocalLib.Kernel.ViscousBalance
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Phase uniqueness with distinct spatial domains

Positive viscosity controls the state directly. At zero viscosity
we assume the state belongs almost everywhere to the flux test domain.
In both cases the conclusion identifies the continuous phase trace.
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

variable {A : Grad μ G} {B : H μ → H μ → Prop} {γ : ℝ → ℝ → Prop}
    {τ T : ℝ} {a b : Curve μ G} {v w : ℝ → H μ}

variable [CompleteSpace G]

theorem positive (ht : 0 ≤ T) (hτ : 0 < τ) (hB : MonotoneLaw B) (hγ : Nondecreasing γ)
    (ha : Flow A B γ τ T a v) (hb : Flow A B γ τ T b w) (h₀ : a.u 0 = b.u 0) :
    EqOn a.u b.u (Icc 0 T) ∧ v =ᵐ[time T] w := by
  obtain ⟨hac,hd⟩ := ha.rate hτ
  obtain ⟨hbc,he⟩ := hb.rate hτ
  have hv : ∀ᵐ t ∂time T, HasDerivAt (a.u-b.u) ((v-w) t) t := by
    filter_upwards [hd,he] with t h k
    exact h.sub k
  have hs := viscous ht hτ ((ha.interval ht).sub (hb.interval ht)) (hac.sub hbc)
    hv (sub_eq_zero.mpr h₀) (dissipative ht hB hγ ha hb h₀)
  have hu : EqOn a.u b.u (Icc 0 T) := fun _ h => sub_eq_zero.mp (hs _ h).1
  refine ⟨hu,?_⟩
  have ho : ∀ᵐ t ∂time T, t ∈ Ioo 0 T := by
    rw [time,← Measure.restrict_congr_set Ioo_ae_eq_Icc]
    exact ae_restrict_mem measurableSet_Ioo
  filter_upwards [hd,he,ho] with t hh hk h
  exact hh.unique (hk.congr_of_eventuallyEq (hu.eventuallyEq_of_mem (Icc_mem_nhds h.1 h.2)))

theorem pure (ht : 0 < T) (hB : MonotoneLaw B) (hγ : Nondecreasing γ)
    (ha : Flow A B γ 0 T a v) (hb : Flow A B γ 0 T b w) (h₀ : a.u 0 = b.u 0)
    (hA : ∀ u m, B u m → ∃ p, A.test u p) : EqOn a.u b.u (Icc 0 T) := by
  have hd : ∀ᵐ t ∂time T, ⟪accum (a.dm-b.dm) t,(a.dm-b.dm) t⟫ ≤ 0 := by
    simpa using dissipative ht.le hB hγ ha hb h₀
  have hz := (DissipativePrimitive.zero (g := a.dm-b.dm) ht.le
    ((ha.interval ht.le).sub (hb.interval ht.le)) hd).1
  apply Measure.eqOn_Icc_of_ae_eq volume ht.ne _ ha.trace hb.trace
  filter_upwards [ha.space,hb.space,ae_restrict_mem (μ := volume) measurableSet_Icc]
    with t h₁ h₂ h
  obtain ⟨_,hp⟩ := hA _ _ h₁.2.2
  obtain ⟨_,hq⟩ := hA _ _ h₂.2.2
  have he := balance ht.le ha hb h₀ h (A.sub hp hq)
  rw [hz t h,inner_zero_left,neg_zero] at he
  exact sub_eq_zero.mp ((inner_self_eq_zero (𝕜 := ℝ)).mp he)

end NonLocalLib.Kernel.ViscousPhase
