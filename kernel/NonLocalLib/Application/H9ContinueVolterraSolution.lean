module

public import NonLocalLib.Application.H9ContinueVolterraInject
import all NonLocalLib.Application.H9Generating
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# H9 · Existence and uniqueness for the integrated fractional equation
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.H9Continue
open Complex Finset
open scoped Real

open Set Filter Topology MeasureTheory
open NonLocalLib.Kernel.SectorIntegral

variable {k m n j : ℕ} {α β ρ τ δ R θ φ r t q a C : ℝ} {z d : ℂ} {cfl : Prop}
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {F G : ℂ → E}

variable {M : Submodule ℂ (E × E)} {p T y s : ℝ}

/-- The integrated fractional evolution equation with initial displacement v.
For 0 < α < 1 the linear coefficient b is zero. In the diffusion-wave case
the linear trace is part of the equation. No transform or estimate occurs
in this definition. -/
structure VolterraSolution (M : Submodule ℂ (E × E)) (α T : ℝ) (v b : E)
    (f u : ℝ → E) : Prop where
  cont : ContinuousOn u (Icc 0 T)
  initial : u 0 = v
  law : ∀ t ∈ Ioc 0 T, graph M (fracI α u t)
    (u t - (v + (t:ℂ) • b) - fracI α f t)

def trajectory (M : Submodule ℂ (E × E)) (m : ℕ) (α : ℝ) (v Av b Ab : E)
    (Y : ℕ → ℝ → E) (t : ℝ) :=
  v + (t:ℂ) • b + forced M m α Av Ab Y t

variable [CompleteSpace E] {Y : ℕ → ℝ → E} {v Av b Ab : E} {f u w : ℝ → E}

omit [CompleteSpace E] in
theorem VolterraSolution.restrict (hu : VolterraSolution M α T v b f u) (ht : t ≤ T) :
    VolterraSolution M α t v b f u :=
  ⟨hu.cont.mono (Icc_subset_Icc le_rfl ht),hu.initial,
    fun _ hr => hu.law _ (Ioc_subset_Ioc le_rfl ht hr)⟩

theorem trajectory_solves (h : Stable k α cfl β θ) (hm : sectorial M)
    (hn : 1 ≤ m) (hY : WeakTimeDerivatives Y m T)
    (hD : IntegrableOn (Y m) (Ioo 0 T)) (hv : graph M v Av) (hb : graph M b Ab) :
    VolterraSolution M α T v b (Y 0) (trajectory M m α v Av b Ab Y) := by
  constructor
  · have hc : Continuous (fun t : ℝ => v + (t:ℂ) • b) := by fun_prop
    exact hc.continuousOn.add (forced_cont h hm hn hD Av Ab)
  · rw [trajectory,forced_zero h hm,ofReal_zero,zero_smul,add_zero,add_zero]
  intro r hr
  unfold trajectory
  rw [add_sub_cancel_left]
  exact evolution_identity h hm hn hr.1 (hY.restrict hr.2)
    (hD.mono_set (Ioo_subset_Ioo le_rfl hr.2)) hv hb

theorem VolterraSolution.unique (hu : VolterraSolution M α T v b f u)
    (hw : VolterraSolution M α T v b f w) (h : Stable k α cfl β θ)
    (hm : sectorial M) (ha : α < 2) (hT : 0 < T) :
    EqOn u w (Icc 0 T) := by
  have he : ∀ r ∈ Ioc 0 T, graph M (fracI α (u-w) r) ((u-w) r) := by
    intro r hr
    have hi := frac_int_on h.pos hr.1 (hu.cont.mono (Icc_subset_Icc le_rfl hr.2))
    have hj := frac_int_on h.pos hr.1 (hw.cont.mono (Icc_subset_Icc le_rfl hr.2))
    have hx := (hu.law r hr).sub (hw.law r hr)
    rw [sub_sub_sub_cancel_right,sub_sub_sub_cancel_right] at hx
    simp only [fracI,Pi.sub_apply,smul_sub,integral_sub hi hj]
    exact hx
  have hh := homogeneous_unique h hm ha hT (hu.cont.sub hw.cont) he
  exact fun _ hr => sub_eq_zero.mp (hh hr)

/-- Exact identification of the reference value used in the BDF error
bound with every continuous solution satisfying the original integrated equation. -/
theorem VolterraSolution.eq_mild (hu : VolterraSolution M α T v b (Y 0) u)
    (h : Stable k α cfl β θ) (hm : sectorial M) (ha : α < 2)
    (hn : 1 ≤ m) (hY : WeakTimeDerivatives Y m T) (hD : IntegrableOn (Y m) (Ioo 0 T))
    (hv : graph M v Av) (hb : graph M b Ab) (ht : t ∈ Ioc 0 T) :
    u t = mild M m α θ v Av b Ab Y t :=
  (hu.unique (trajectory_solves h hm hn hY hD hv hb) h hm ha (ht.1.trans_le ht.2)
    (Ioc_subset_Icc_self ht)).trans (forced_exact h hm hn ht.1 _ _ _ _ _)

#print axioms trajectory_solves
#print axioms VolterraSolution.eq_mild

end NonLocalLib.Application.H9Continue
