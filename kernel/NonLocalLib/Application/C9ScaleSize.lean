module

public import NonLocalLib.Application.C9ScaleSeries
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Lp bounds on sums and Bessel averages in the Plancherel class
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.C9.Scale
open MeasureTheory Filter Topology Set Metric
open Real
open scoped ENNReal NNReal Classical BigOperators

open scoped FourierTransform RealInnerProductSpace ComplexConjugate SchwartzMap
open NonLocalLib.Kernel

variable {n : ℕ} {s a b c C t r : ℝ}
local notation "X" => Space n

open Dirichlet Rotation
open C10.Inversion hiding riesz
open scoped ContDiff

variable {u f v : Space n → ℝ} {z w : Space n → ℂ} {p q : ℝ≥0∞}

open C10.Average

variable {U V W : Field n} {T : Field n →L[ℝ] Field n}


theorem ep_one (hr : 1 ≤ r) : 1 ≤ ENNReal.ofReal r :=
  ENNReal.ofReal_one ▸ ENNReal.ofReal_le_ofReal hr

theorem sum_mem (h : InP r U) (g : InP r V) : InP r (U+V : Field n) :=
  (h.add g).ae_eq (Lp.coeFn_add _ _).symm

theorem sub_mem (h : InP r U) (g : InP r V) : InP r (U-V : Field n) :=
  (h.sub g).ae_eq (Lp.coeFn_sub _ _).symm

theorem scale_mem (a : ℝ) (h : InP r U) : InP r (a • U : Field n) :=
  (h.const_smul a).ae_eq (Lp.coeFn_smul _ _).symm

theorem add_size (hr : 1 ≤ r) (h : InP r U) (g : InP r V) :
    size r (U+V : Field n) ≤ size r U + size r V := by
  rw [size_congr r (Lp.coeFn_add U V),size,size,size,← ENNReal.toReal_add h.eLpNorm_ne_top g.eLpNorm_ne_top]
  exact ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨h.eLpNorm_ne_top,g.eLpNorm_ne_top⟩)
    (eLpNorm_add_le (ep_one hr))

theorem sub_size (hr : 1 ≤ r) (h : InP r U) (g : InP r V) :
    size r (U-V : Field n) ≤ size r U + size r V := by
  rw [size_congr r (Lp.coeFn_sub U V),size,size,size,← ENNReal.toReal_add h.eLpNorm_ne_top g.eLpNorm_ne_top]
  exact ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨h.eLpNorm_ne_top,g.eLpNorm_ne_top⟩)
    (eLpNorm_sub_le (ep_one hr))

theorem smul_size (r a : ℝ) (U : Field n) :
    size r (a • U : Field n) = |a| * size r U := by
  rw [size_congr r (Lp.coeFn_smul a U),size,size,eLpNorm_const_smul,ENNReal.toReal_mul]
  simp

theorem fin_size {ι : Type*} (hr : 1 ≤ r) (I : Finset ι) {F : ι → Field n}
    (h : ∀ i, InP r (F i)) : InP r (∑ i ∈ I, F i : Field n) ∧
    size r (∑ i ∈ I, F i : Field n) ≤ ∑ i ∈ I, size r (F i) := by
  induction I using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    rw [size_congr r (Lp.coeFn_zero ℝ 2 volume)]
    exact ⟨MemLp.zero.ae_eq (Lp.coeFn_zero _ _ _).symm,by simp [size]⟩
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi,Finset.sum_insert hi]
    exact ⟨sum_mem (h i) ih.1,(add_size hr (h i) ih.1).trans (add_le_add le_rfl ih.2)⟩

theorem bessel_le (n : ℕ) (hs : 0 < s) (hr : 1 ≤ r) : Bounded (J n s) r 1 := by
  intro U hu
  have h := Gop_ae hs (by norm_num) U
  rw [Gop_eq] at h
  have he := convolve_est hs (ep_one hr) ENNReal.ofReal_ne_top hu
  refine ⟨he.1.ae_eq h.symm,?_⟩
  rw [one_mul,size_congr _ h]
  exact ENNReal.toReal_mono hu.eLpNorm_ne_top he.2

theorem bessel_L2 (hs : 0 < s) (U : Field n) : ‖J n s U‖ ≤ ‖U‖ := by
  have h := bessel_le n hs (r:=2) (by norm_num)
  simp only [Rotation.Bounded,InP,size,ENNReal.ofReal_ofNat,one_mul] at h
  exact (h U (Lp.memLp U)).2

end NonLocalLib.Application.C9.Scale
