module

public import NonLocalLib.Application.H9ContinueVolterraZero
import all NonLocalLib.Application.H9Generating
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# H9 · Uniqueness by repeated use of the fundamental theorem of calculus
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

variable [CompleteSpace E] {u : ℝ → E}

theorem vanishing_primitive (hT : 0 < T) (hu : ContinuousOn u (Icc 0 T))
    (hz : ∀ t ∈ Ioc 0 T, (∫ s in (0:ℝ)..t, u s) = 0) :
    EqOn u (fun _ => 0) (Icc 0 T) := by
  have he : EqOn u (fun _ => 0) (Ioo 0 T) := by
    intro t ht
    have hc : ContinuousOn u (Ioo 0 T) := hu.mono Ioo_subset_Icc_self
    have hi : IntervalIntegrable u volume 0 t :=
      ContinuousOn.intervalIntegrable (by
        rw [uIcc_of_le ht.1.le]
        exact hu.mono (Icc_subset_Icc le_rfl ht.2.le))
    have hd := intervalIntegral.integral_hasDerivAt_right hi
      (ContinuousOn.stronglyMeasurableAtFilter isOpen_Ioo hc _ ht)
      (hc.continuousAt (isOpen_Ioo.mem_nhds ht))
    have he : (fun _ : ℝ => (0:E)) =ᶠ[𝓝 t] (fun b => ∫ s in (0:ℝ)..b, u s) := by
      filter_upwards [isOpen_Ioo.mem_nhds ht] with x hx
      exact (hz x ⟨hx.1,hx.2.le⟩).symm
    exact (hd.congr_of_eventuallyEq he).unique (hasDerivAt_const t (0:E))
  exact he.of_subset_closure hu continuousOn_const Ioo_subset_Icc_self
    (by rw [closure_Ioo hT.ne])

theorem tail_primitive (hu : ContinuousOn u (Icc 0 t)) (j : ℕ) :
    taylorTail (fun r => ∫ s in (0:ℝ)..r, u s) (j+1) t = taylorTail u (j+2) t := by
  have hf : IntegrableOn (fun s => divided j (t-s)) (Ioo 0 t) :=
    ((divided_cont j).comp (continuous_const.sub continuous_id)).continuousOn.integrableOn_Icc.mono_set
      Ioo_subset_Icc_self
  have hi : IntegrableOn u (Ioo 0 t) := hu.integrableOn_Icc.mono_set Ioo_subset_Icc_self
  rw [taylor_integral,taylor_integral]
  refine Eq.trans ?_ ((triangular_exchange hf hi).trans ?_)
  · apply setIntegral_congr_fun measurableSet_Ioo
    intro r hr
    dsimp only
    rw [intervalIntegral.integral_of_le hr.1.le,integral_Ioc_eq_integral_Ioo]
  apply setIntegral_congr_fun measurableSet_Ioo
  intro r hr
  dsimp only
  rw [divided_integral j hr.2.le]

theorem vanishing_tail (hT : 0 < T) (hu : ContinuousOn u (Icc 0 T)) (j : ℕ)
    (hz : ∀ t ∈ Ioc 0 T, taylorTail u (j+1) t = 0) :
    EqOn u (fun _ => 0) (Icc 0 T) := by
  induction j generalizing u with
  | zero =>
    apply vanishing_primitive hT hu
    intro t ht
    rw [intervalIntegral.integral_of_le ht.1.le,integral_Ioc_eq_integral_Ioo]
    simpa only [taylor_integral u 0,divided,pow_zero,Nat.factorial_zero,Nat.cast_one,
      div_one,one_smul] using hz t ht
  | succ j ih =>
    have he := intervalIntegral.continuousOn_primitive_interval
      (f := u) (μ := volume) (a := 0) (b := T)
      (by rw [uIcc_of_le hT.le]; exact hu.integrableOn_Icc)
    rw [uIcc_of_le hT.le] at he
    have hh := ih he (fun t ht => (tail_primitive
      (hu.mono (Icc_subset_Icc le_rfl ht.2)) j).trans (hz _ ht))
    exact vanishing_primitive hT hu (fun t ht => hh (Ioc_subset_Icc_self ht))

theorem homogeneous_unique (h : Stable k α cfl β θ) (hm : sectorial M)
    (ha : α < 2) (hT : 0 < T) (hu : ContinuousOn u (Icc 0 T))
    (he : ∀ t ∈ Ioc 0 T, graph M (fracI α u t) (u t)) :
    EqOn u (fun _ => 0) (Icc 0 T) := by
  refine vanishing_tail hT hu 4 ?_
  intro t ht
  exact homogeneous_zero_tail h hm ha ht.1 (hu.mono (Icc_subset_Icc le_rfl ht.2))
    (fun _ hr => he _ (Ioc_subset_Ioc le_rfl ht.2 hr))

#print axioms homogeneous_unique

end NonLocalLib.Application.H9Continue
