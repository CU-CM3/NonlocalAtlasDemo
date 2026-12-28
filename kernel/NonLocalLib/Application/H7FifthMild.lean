module

public import NonLocalLib.Application.H7FifthZero

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# H7 · The weak Volterra initial-value problem for a bounded elliptic inverse
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.H7.Fifth
open NonLocalLib.Application.H7.OneSided
open Real Filter Topology Set MeasureTheory
open scoped RealInnerProductSpace ComplexConjugate NNReal
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  {T U : E →ₗ[ℂ] E} {f g u v : E} {z w : ℂ} {K d θ α τ t R r φ : ℝ}
open NonLocalLib.Application.H9Continue
variable [CompleteSpace E] {p q a : ℝ} {x y : ℝ → E} {smooth : Bool}


/-- Applying the elliptic inverse to the homogeneous Caputo equation
in integrated form. Here T is the positive weak inverse and v the trace. -/
structure Mild (T : E →ₗ[ℂ] E) (α t : ℝ) (v : E) (x : ℝ → E) : Prop where
  cont : ContinuousOn x (Icc 0 t)
  trace : x 0 = v
  law : ∀ r ∈ Ioc 0 t, T (v-x r) = fracI α x r

omit [CompleteSpace E] in
theorem Mild.restrict (h : Mild T α t v x) (hr : r ≤ t) : Mild T α r v x :=
  ⟨h.cont.mono (Icc_subset_Icc le_rfl hr),h.trace,fun _ h' => h.law _ (Ioc_subset_Ioc le_rfl hr h')⟩

omit [CompleteSpace E] in
theorem frac_sub_on (ha : 0 < α) (ht : 0 < t)
    (hx : ContinuousOn x (Icc 0 t)) (hy : ContinuousOn y (Icc 0 t)) :
    fracI α (fun s => x s - y s) t = fracI α x t - fracI α y t := by
  simp only [fracI,smul_sub,integral_sub (frac_int_on ha ht hx) (frac_int_on ha ht hy)]

theorem frac_linear_on (ha : 0 < α) (ht : 0 < t)
    (hx : ContinuousOn x (Icc 0 t)) (L : E →L[ℂ] E) :
    fracI α (fun s => L (x s)) t = L (fracI α x t) := by
  rw [fracI,fracI,← ContinuousLinearMap.integral_comp_comm _ (frac_int_on ha ht hx)]
  simp only [map_smul]

theorem frac_constant_on (ha : 0 < α) (ha' : α < 1) (ht : 0 < t) (v : E) :
    fracI α (fun _ => v) t = gammaWeight (1+α) t • v := by
  obtain ⟨_,h⟩ := (stable_sub (k := 1) le_rfl (by norm_num) ha ha').exists
  simpa [divided] using frac_monomial h 0 ht v

theorem Mild.test (A : Narrow K d θ) (ha : 0 < α) (ha' : α < 1)
    (ht : 0 < t) (h : Mild T α t v x) (L : E →L[ℂ] E)
    (hL : ∀ y, L (T y) = 0) : ∀ r ∈ Icc 0 t, L (x r) = 0 := by
  have hc : ContinuousOn (fun r => L (x r)) (Icc 0 t) := L.continuous.comp_continuousOn h.cont
  apply integrated_zero A ha ha' (zero_sectorial _) ht hc
  intro r hr
  rw [frac_linear_on ha hr.1 (h.restrict hr.2).cont,← h.law r hr,hL]
  simp

#print axioms Mild.test

end NonLocalLib.Application.H7.Fifth
