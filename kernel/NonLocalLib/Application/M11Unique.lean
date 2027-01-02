module

public import NonLocalLib.Application.M11Solutions
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# M11, comparison in the larger weak solution class

For every positive viscosity, the nonlocal phase is unique without a
spatial H¹ assumption. A nonzero constant initial phase fixes both
auxiliary fields. The local phase is unique also at zero viscosity.
-/

@[expose] public section
noncomputable section

namespace NonLocalLib.Application.M11.Limit

open MeasureTheory Filter Topology Metric Set
open scoped ENNReal NNReal RealInnerProductSpace Classical

open Function

open NonLocalLib.Kernel ConservedPhase ViscousPhase RegionField RadialMass
open AbsoluteGraph SelectionLimit PhaseTests

variable {d : ℕ} (D : Region d)

def LocalUnique (τ : ℝ) : Prop :=
  ∀ a b v w, Flow (grad D) (minusLap D) Supports τ 1 a v →
    Flow (grad D) (minusLap D) Supports τ 1 b w → a.u 0 = b.u 0 → EqOn a.u b.u (Icc 0 1)

theorem unique_local {τ : ℝ} (ht : 0 ≤ τ) : LocalUnique D τ := by
  intro a b v w ha hb h₀
  rcases ht.eq_or_lt with h|h
  · subst τ
    exact ViscousPhase.pure zero_lt_one (local_mono D) mono_graph ha hb h₀ (local_domain D)
  exact (positive zero_le_one h (local_mono D) mono_graph ha hb h₀).1

def NonlocalUnique (τ : ℝ) (K : Kernel d) : Prop :=
  ∀ a b v w, Flow (grad D) (Bonds K) Supports τ 1 a v →
    Flow (grad D) (Bonds K) Supports τ 1 b w → a.u 0 = b.u 0 →
      EqOn a.u b.u (Icc 0 1) ∧ v =ᵐ[time 1] w

theorem unique_nonlocal {τ : ℝ} {K : Kernel d} (ht : 0 < τ) (hK : ∀ x y, 0 ≤ K x y) :
    NonlocalUnique D τ K := by
  intro a b v w ha hb h₀
  exact positive zero_le_one ht (ViscousPhase.monotone hK) mono_graph ha hb h₀

def Determined (τ : ℝ) (K : Kernel d) (r s : ℝ) : Prop :=
  ∀ a v, Flow (grad D) (Bonds K) Supports τ 1 a v → a.u 0 = Const (vol D) r →
    EqOn a.u (steady D r s).u (Icc 0 1) ∧ a.m =ᵐ[time 1] (steady D r s).m ∧
    a.q =ᵐ[time 1] (steady D r s).q

theorem fixed_selection {τ r s : ℝ} {K : Kernel d} (hu : NonlocalUnique D τ K)
    (hs : Supports r s) (he : ∀ z, Supports r z → z = s) : Determined D τ K r s := by
  intro a v h h₀
  obtain ⟨hf,hv⟩ := hu _ _ _ _ h (steady_nonlocal D τ K hs).2.2.1 h₀
  have H : ∀ᵐ t ∂time 1, a.m t = Const (vol D) s ∧ a.q t = Const (vol D) s := by
    filter_upwards [hv,h.space,show ∀ᵐ t ∂time 1, t ∈ Icc 0 1 from ae_restrict_mem measurableSet_Icc]
      with t ht hx hm
    have ha : a.u t = Const (vol D) r := hf hm
    have hb := hx.2.2.value
    have hg := hx.2.1
    rw [ha] at hg
    rw [ha,ht,smul_zero,sub_zero] at hb
    have hq : a.q t = Const (vol D) s := by
      apply Lp.ext
      filter_upwards [hg,const_ae (vol D) r,const_ae (vol D) s] with x h₁ h₂ h₃
      rw [h₂] at h₁
      exact (he _ h₁).trans h₃.symm
    exact ⟨(sub_eq_zero.mp (hb.unique (const_action K r))).trans hq,hq⟩
  exact ⟨hf,H.mono fun _ h => h.1,H.mono fun _ h => h.2⟩

end NonLocalLib.Application.M11.Limit
