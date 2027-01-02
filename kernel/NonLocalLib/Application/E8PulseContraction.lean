module

public import NonLocalLib.Application.E8PathsEvolution
public import NonLocalLib.Application.B8JumpSigns
public import Mathlib.Analysis.SpecialFunctions.Arsinh
public import NonLocalLib.Application.E8PulsePhysical
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# E8 · Contraction, uniqueness and the tested evolution law
-/

@[expose] public section
noncomputable section

namespace NonLocalLib.Application.E8.Pulse

open MeasureTheory Filter Topology Metric Set
open scoped ENNReal NNReal RealInnerProductSpace Classical

open NonLocalLib.Kernel NonLocalLib.Kernel.JumpForm NonLocalLib.Kernel.MintyStep
open NonLocalLib.Application.B8.Jump NonLocalLib.Application.B7.Flow

variable {α c M T r : ℝ}

variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
    {J : X →L[ℝ] H}

open NonLocalLib.Application.E8.Boundary (clip clip_bound clip_eq clip_lip)
open Real (sinh arsinh)
variable {k : ℕ} {a b : ℝ}

variable {x y p q : X} {u w : ℝ → X} {g f : H}

theorem Pair.order (h : Pair J x p g) (h' : Pair J y q f) : 0 ≤ ⟪x-y,p-q⟫ := by
  rw [← h.1,← h'.1,← map_sub,ContinuousLinearMap.adjoint_inner_left,map_sub,L2.inner_def]
  apply integral_nonneg_of_ae
  filter_upwards [h.2,h'.2,Lp.coeFn_sub g f,Lp.coeFn_sub (J p) (J q)]
    with t h₁ h₂ h₃ h₄
  rw [h₃,h₄,Pi.sub_apply,Pi.sub_apply,h₁,h₂,Real.inner_apply]
  rcases le_total (g t) (f t) with he|he
  · exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr he)
      (sub_nonpos.mpr (Real.arsinh_le_arsinh.mpr he))
  · exact mul_nonneg (sub_nonneg.mpr he) (sub_nonneg.mpr (Real.arsinh_le_arsinh.mpr he))

theorem Solution.contract (hu : Solution J T x u) (hw : Solution J T y w)
    {s : ℝ} (hs : s ∈ Icc 0 T) : ‖u s-w s‖ ≤ ‖x-y‖ := by
  obtain ⟨h₀,v,U,hv,_,he⟩ := hu
  obtain ⟨h₀',z,W,hz,_,hf⟩ := hw
  have hc : AbsolutelyContinuousOnInterval u 0 s := by
    simpa using hv.translate hs.1 (h := 0) (by simp) (by simpa using hs.2)
  have hc' : AbsolutelyContinuousOnInterval w 0 s := by
    simpa using hz.translate hs.1 (h := 0) (by simp) (by simpa using hs.2)
  rw [← h₀,← h₀']
  apply Ascending.contract (u := fun t => u t-w t) (v := fun t => v t-z t) hs.1 (hc.sub hc')
  filter_upwards [hv.derivative,hz.derivative,(ae_restrict_iff' measurableSet_Ioc).mp he,
    (ae_restrict_iff' measurableSet_Ioc).mp hf,
    Ioo_ae_eq_Icc (μ := volume) (a := 0) (b := T)] with t h₁ h₂ h₃ h₄ he' ht
  have hi : t ∈ Ioo 0 T := by
    rw [he']
    exact ⟨ht.1,ht.2.trans hs.2⟩
  have ha := (h₃ (Ioo_subset_Ioc_self hi)).order (h₄ (Ioo_subset_Ioc_self hi))
  rw [show -v t - -z t = -(v t-z t) by abel,inner_neg_right] at ha
  exact ⟨(h₁ hi).sub (h₂ hi),neg_nonneg.mp ha⟩

theorem Solution.unique (hu : Solution J T x u) (hw : Solution J T x w) :
    EqOn u w (Icc 0 T) := by
  intro t ht
  have he := hu.contract hw ht
  rw [sub_self,norm_zero] at he
  exact sub_eq_zero.mp (norm_le_zero_iff.mp he)

theorem Pair.test (hj : Realizes α c J) (h : Pair J x p g) (z : X) :
    ⟪z,x⟫ = ⟪J z,g⟫ ∧ ⟪z,-p⟫ = -form (kernel α c) (J p) (J z) := by
  rw [← h.1,ContinuousLinearMap.adjoint_inner_right,inner_neg_right,hj.pair]
  exact ⟨rfl,rfl⟩

end NonLocalLib.Application.E8.Pulse
