module

public import NonLocalLib.Kernel.RegionLift
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# The tested difference of two driven trajectories

The initial flux accounts for a nonzero initial difference. The
interaction appears with its full coefficient before estimating
either the forcing or the smooth perturbation.
-/

@[expose] public section
noncomputable section

namespace NonLocalLib.Kernel.RegionField

open MeasureTheory Filter Topology Metric Set
open scoped ENNReal NNReal RealInnerProductSpace Classical

open Function

open NonLocalLib.Kernel ConservedPhase RadialMass

variable {d : ℕ}

open ViscousPhase DissipativePrimitive Trajectory

variable {D : Region d} {K : Ambient d → Ambient d → ℝ} {γ : ℝ → ℝ → Prop}
    {P : Field D → Field D} {τ T L : ℝ} {a b : Run D} {r : Vector D}

def fluxPath (a b : Run D) (r : Vector D) (t : ℝ) := r + accum (a.p-b.p) t

def interaction (K : Ambient d → Ambient d → ℝ) (a b : Run D) (t : ℝ) :=
  form K ((a.u-b.u) t) ((a.u-b.u) t)

def forcing (a b : Run D) (t : ℝ) := ‖(a.g-b.g) t‖^2

def Perturbation (P : Field D → Field D) (L : ℝ) : Prop :=
  0 ≤ L ∧ ∀ u v, ‖P u - P v‖ ≤ L * ‖u-v‖

theorem Driven.interval (h : Driven D K γ P τ T a) (hT : 0 ≤ T) :
    IntervalIntegrable a.p volume 0 T :=
  (intervalIntegrable_iff_integrableOn_Ioc_of_le hT).mpr
    (h.flux_integrable.mono_set Ioc_subset_Icc_self)

theorem Driven.representation (ha : Driven D K γ P τ T a) (hb : Driven D K γ P τ T b)
    (hT : 0 ≤ T) (hr : Represents (a.u 0-b.u 0) r) {t : ℝ} (ht : t ∈ Icc 0 T) :
    Represents ((a.u-b.u) t) (fluxPath a b r t) := by
  intro z p hp
  have he := ha.test hT ht hp
  have hf := hb.test hT ht hp
  have hg := hr z p hp
  rw [fluxPath,DissipativePrimitive.sub hT (ha.interval hT) (hb.interval hT) ht]
  simp only [Pi.sub_apply,inner_add_left,inner_sub_left] at he hf hg ⊢
  linarith

theorem Driven.interaction (ha : Driven D K γ P τ T a) (hb : Driven D K γ P τ T b) :
    ∀ᵐ t ∂time T, ⟪(a.b-b.b) t,(a.u-b.u) t⟫ = RegionField.interaction K a b t := by
  filter_upwards [ha.law,hb.law] with t h k
  exact (h.2.1.gap k.2.1).2

theorem Driven.tested_gap (ha : Driven D K γ P τ T a) (hb : Driven D K γ P τ T b)
    (hT : 0 ≤ T) (hr : Represents (a.u 0-b.u 0) r) (hg : Nondecreasing γ)
    (hp : Perturbation P L) :
    ∀ᵐ t ∂time T, ⟪fluxPath a b r t,(a.p-b.p) t⟫ + τ * ⟪(a.u-b.u) t,(a.v-b.v) t⟫ +
      RegionField.interaction K a b t ≤ ‖(a.g-b.g) t‖ * ‖(a.u-b.u) t‖ + L * ‖(a.u-b.u) t‖^2 := by
  filter_upwards [ha.law,hb.law,ha.interaction hb,
    show ∀ᵐ t ∂time T, t ∈ Icc 0 T from ae_restrict_mem measurableSet_Icc] with t hu hv hi ht
  have h := (ha.representation hb hT hr ht) _ _ ((grad D).sub hu.1 hv.1)
  have hs := selection_mono hg hu.2.2.1 hv.2.2.1
  have h₁ := abs_real_inner_le_norm (a.g t-b.g t) (a.u t-b.u t)
  have h₂ := (abs_real_inner_le_norm (P (a.u t)-P (b.u t)) (a.u t-b.u t)).trans
    (mul_le_mul_of_nonneg_right (hp.2 _ _) (norm_nonneg _))
  rw [real_inner_comm,hu.2.2.2,hv.2.2.2] at h
  simp only [Pi.sub_apply] at h hi ⊢
  rw [real_inner_comm (a.v t-b.v t)]
  have hl := (abs_le.mp h₁).2
  have hm := (abs_le.mp h₂).1
  simp only [inner_add_left,inner_sub_left,real_inner_smul_left] at h hi hl hm hs ⊢
  linarith only [h,hi,hl,hm,hs]

end NonLocalLib.Kernel.RegionField
