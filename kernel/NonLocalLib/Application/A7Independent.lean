module

public import NonLocalLib.Application.A7ExteriorLaw
public import NonLocalLib.Application.A7RadialData
public import NonLocalLib.Application.A7Shell
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# A7 · Two strictly positive data with independent limiting profiles
-/

@[expose] public section
noncomputable section

namespace NonLocalLib.Application.A7.Fifth.Shell

open MeasureTheory Filter Topology Metric Set
open scoped ENNReal NNReal RealInnerProductSpace Classical

open NonLocalLib.Kernel NonLocalLib.Kernel.Semigroup ProfileFlow RadialMoment
open Jump.Square Real

theorem bounded : Bornology.IsBounded interval := isBounded_Ioo _ _

theorem data :
    ∃ u v : SquareData interval, Represents interval u (fun _ => 1) ∧
      Represents interval v (fun x => 2+x) ∧
      (∀ x ∈ interval, 0 < 2+x ∧ 2+x ≤ 3) ∧
      (∀ a : ℝ, v ≠ a • u) := by
  let _ := finite_volume bounded
  let μ := volume.restrict interval
  let u := Lp.const 2 μ (1:ℝ)
  have hi := ae_restrict_mem (μ:=volume) (show MeasurableSet interval from measurableSet_Ioo)
  have hf : Continuous (fun x : ℝ => 2+x) := by fun_prop
  have hh : ∀ x ∈ interval, 0 < 2+x ∧ 2+x ≤ 3 := fun x hx =>
    ⟨by linarith [hx.1],by linarith [hx.2]⟩
  have hm : MemLp (fun x : ℝ => 2+x) 2 μ := by
    apply MemLp.of_bound hf.aestronglyMeasurable 3
    filter_upwards [hi] with x hx
    rw [Real.norm_of_nonneg (hh x hx).1.le]
    exact (hh x hx).2
  let v := hm.toLp _
  refine ⟨u,v,⟨continuousOn_const,Lp.coeFn_const _ _ _⟩,⟨hf.continuousOn,hm.coeFn_toLp⟩,
    hh,fun a ha => ?_⟩
  have he : (fun x => 2+x) =ᵐ[μ] fun _ => a := by
    have hv : ⇑v =ᵐ[μ] fun x => 2+x := hm.coeFn_toLp
    rw [ha] at hv
    filter_upwards [hv,Lp.coeFn_smul a u,Lp.coeFn_const 2 μ (1:ℝ)] with x hx hy hz
    rw [← hx,hy,Pi.smul_apply,smul_eq_mul]
    unfold u
    rw [hz,Function.const_apply,mul_one]
  have hs : interval ⊆ closure (interior interval) := by
    rw [(show IsOpen interval from isOpen_Ioo).interior_eq]
    exact subset_closure
  have heq := Measure.eqOn_of_ae_eq he hf.continuousOn continuousOn_const hs
  have h₁ : 2+(0:ℝ) = a := heq (show (0:ℝ) ∈ interval by norm_num [interval])
  have h₂ : 2+(1/2:ℝ) = a := heq (show (1/2:ℝ) ∈ interval by norm_num [interval])
  linarith

-- claim: A7-t2@2
/-- A compactly supported continuous even density with a positive
quadratic Fourier coefficient. Two bounded, strictly positive data on
the same smooth interval give nonproportional limiting profiles. -/
theorem independent :
    letI := finite_volume bounded
    ∃ (J : ℝ → ℝ) (A : Mass interval →L[ℝ] Mass interval)
      (v w : ℝ → SquareData interval), TestLaw J ∧ Exterior J interval A ∧
      firstValue J interval = 1 ∧ (∀ x ∈ interval, 0 < 2+x ∧ 2+x ≤ 3) ∧
      Represents interval (v 0) (fun _ => 1) ∧ Represents interval (w 0) (fun x => 2+x) ∧
      Lifted interval (v 0) A v ∧ Lifted interval (w 0) A w ∧
      normalized 1 v = (fun _ => v 0) ∧ normalized 1 w = (fun _ => w 0) ∧
      (∀ a : ℝ, w 0 ≠ a • v 0) := by
  let _ := finite_volume bounded
  obtain ⟨J,hJ,hj⟩ := kernel
  obtain ⟨A,φ,hA,hφ,_,hs⟩ := exterior_law (U:=interval) isOpen_Ioo bounded
    ⟨0,by norm_num [interval]⟩ hJ.continuous hJ.base
  have he := level hφ hj
  obtain ⟨a,b,h₁,h₂,h₃,h₄⟩ := data
  obtain ⟨v,rfl,hv,_,_,_,_,hf,_⟩ := hs a
  obtain ⟨w,rfl,hw,_,_,_,_,hg,_⟩ := hs b
  exact ⟨J,A,v,w,hJ,hA,he,h₃,h₁,h₂,hv,hw,by simpa [he] using hf he,
    by simpa [he] using hg he,h₄⟩

#print axioms independent

end NonLocalLib.Application.A7.Fifth.Shell
