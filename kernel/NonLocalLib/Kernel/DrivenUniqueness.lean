module

public import NonLocalLib.Kernel.DrivenBounds
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Stability for equal means and uniqueness for equal data

No Poincaré constant is needed when the initial states coincide.
Where the graph is single-valued one also obtains uniqueness of the
selection and the chemical potential.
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

def cap (C τ T L : ℝ) (a b : Run D) :=
  3 * Real.exp (rate L τ * T) *
    ((C^2+τ)*‖a.u 0-b.u 0‖^2 + bill a b T)

theorem Driven.equal_means (ha : Driven D K γ P τ T a) (hb : Driven D K γ P τ T b)
    (hT : 0 ≤ T) (hτ : 0 < τ) {C : ℝ} (hC : Poincare D C)
    (hm : FinitePhase.average (vol D) (a.u 0) = FinitePhase.average (vol D) (b.u 0))
    (hk : ∀ x y, 0 ≤ K x y) (hg : Nondecreasing γ) (hp : Perturbation P L)
    {s t : ℝ} (hs : s ∈ Icc 0 T) (ht : t ∈ Icc 0 T) :
    dual D (a.u s-b.u s)^2 + τ * ‖a.u t-b.u t‖^2 + dissipation K a b T ≤
      cap C τ T L a b := by
  obtain ⟨r,hr,hn⟩ := hC.flux (w := a.u 0 - b.u 0) (by rw [map_sub,hm,sub_self])
  apply (ha.stability hb hT hτ hr hk hg hp hs ht).trans
  unfold cap control
  rw [← mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [add_mul]
  have he := pow_le_pow_left₀ (norm_nonneg _) hn 2
  rw [mul_pow] at he
  linarith

theorem Driven.identical (ha : Driven D K γ P τ T a) (hb : Driven D K γ P τ T b)
    (hT : 0 ≤ T) (hτ : 0 < τ) (hk : ∀ x y, 0 ≤ K x y) (hg : Nondecreasing γ)
    (hp : Perturbation P L) (h₀ : a.u 0 = b.u 0) (hf : a.g =ᵐ[time T] b.g) :
    EqOn a.u b.u (Icc 0 T) ∧ a.v =ᵐ[time T] b.v := by
  have he : bill a b T = 0 := by
    rw [bill_eq a b hT]
    apply integral_eq_zero_of_ae
    filter_upwards [hf] with t ht
    simp [ht]
  have hz : Represents (a.u 0-b.u 0) (0 : Vector D) := by
    intro _ _ _
    simp [h₀]
  have hu : EqOn a.u b.u (Icc 0 T) := by
    intro t ht
    have hb' := (running_lower hk ht.1 τ a b 0).trans (ha.prefix_bound hb hT hτ hz hk hg hp ht)
    simp only [control,h₀,sub_self,norm_zero,he,Pi.sub_apply] at hb'
    by_contra h
    have hpos := mul_pos hτ (sq_pos_of_pos (norm_sub_pos_iff.mpr h))
    linarith
  refine ⟨hu,?_⟩
  have ho : ∀ᵐ t ∂time T, t ∈ Ioo 0 T := by
    rw [time,← Measure.restrict_congr_set Ioo_ae_eq_Icc]
    exact ae_restrict_mem measurableSet_Ioo
  filter_upwards [ho,ha.time_derivative,hb.time_derivative] with t h h₁ h₂
  exact h₁.unique (h₂.congr_of_eventuallyEq (hu.eventuallyEq_of_mem (Icc_mem_nhds h.1 h.2)))

theorem Driven.auxiliary (ha : Driven D K γ P τ T a) (hb : Driven D K γ P τ T b)
    (hu : EqOn a.u b.u (Icc 0 T)) (hv : a.v =ᵐ[time T] b.v) (hf : a.g =ᵐ[time T] b.g)
    (hs : ∀ r s t, γ r s → γ r t → s = t) :
    a.m =ᵐ[time T] b.m ∧ a.q =ᵐ[time T] b.q := by
  have h : ∀ᵐ t ∂time T, a.m t = b.m t ∧ a.q t = b.q t := by
    filter_upwards [ha.law,hb.law,hv,hf,show ∀ᵐ t ∂time T, t ∈ Icc 0 T from
      ae_restrict_mem measurableSet_Icc] with t h₁ h₂ h₃ h₄ ht
    rw [hu ht] at h₁
    have hb' := h₁.2.1.value.unique h₂.2.1.value
    have hq : a.q t = b.q t := by
      apply Lp.ext
      filter_upwards [h₁.2.2.1,h₂.2.2.1] with _ h₅ h₆
      exact hs _ _ _ h₅ h₆
    exact ⟨by rw [h₁.2.2.2,h₂.2.2.2,hb',h₃,h₄,hq],hq⟩
  exact ⟨h.mono fun _ h => h.1,h.mono fun _ h => h.2⟩

end NonLocalLib.Kernel.RegionField
