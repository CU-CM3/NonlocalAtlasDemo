module

public import NonLocalLib.Application.E8PathsEvolution
public import NonLocalLib.Application.B8JumpSigns
public import Mathlib.Analysis.SpecialFunctions.Arsinh
public import NonLocalLib.Application.E8PulseClamp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# E8 · The bounded pressure set and its inverse law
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

def bounded (k : ℕ) (J : X →L[ℝ] H) : Set X :=
  {x | ∀ᵐ t ∂(volume : Measure ℝ), |J x t| ≤ k}

omit [CompleteSpace X] in
theorem closed (k : ℕ) (J : X →L[ℝ] H) : IsClosed (bounded k J) := by
  apply IsSeqClosed.isClosed
  intro u x hu ht
  obtain ⟨_,_,he⟩ := (tendstoInMeasure_of_tendsto_Lp ((J.continuous.tendsto _).comp ht)).exists_seq_tendsto_ae
  have h : ∀ᵐ t ∂(volume : Measure ℝ), ∀ n, |J (u n) t| ≤ k := ae_all_iff.mpr hu
  filter_upwards [h,he] with t h' he'
  exact le_of_tendsto he'.abs (.of_forall fun _ => h' _)

omit [CompleteSpace X] in
theorem interval (k : ℕ) (J : X →L[ℝ] H) : Convex ℝ (bounded k J) := by
  intro x hx y hy a b ha hb he
  change ∀ᵐ t ∂(volume : Measure ℝ), |J (a • x + b • y) t| ≤ k
  rw [map_add,map_smul,map_smul]
  filter_upwards [hx,hy,Lp.coeFn_add (a • J x) (b • J y),Lp.coeFn_smul a (J x),
    Lp.coeFn_smul b (J y)] with t hx' hy' h₁ h₂ h₃
  rw [h₁,Pi.add_apply,h₂,h₃,Pi.smul_apply,Pi.smul_apply]
  exact abs_le.mpr (convex_Icc (-(k:ℝ)) k (abs_le.mp hx') (abs_le.mp hy') ha hb he)

def fill (k : ℕ) (u : H) : H := (lip k).compLp (zero k) u

theorem fill_ae (k : ℕ) (u : H) :
    ∀ᵐ t ∂(volume : Measure ℝ), fill k u t = truncate k (u t) :=
  (lip k).coeFn_compLp (zero k) u

def law (k : ℕ) (J : X →L[ℝ] H) (x : X) := J.adjoint (fill k (J x))

theorem law_zero (k : ℕ) (J : X →L[ℝ] H) : law k J 0 = 0 := by
  rw [law,map_zero,fill,(lip k).compLp_zero,map_zero]

theorem law_lip (k : ℕ) (J : X →L[ℝ] H) : ∃ L, LipschitzWith L (law k J) :=
  ⟨_,J.adjoint.lipschitzWith.comp (((lip k).lipschitzWith_compLp (zero k)).comp J.lipschitzWith)⟩

theorem law_mono (k : ℕ) (J : X →L[ℝ] H) : Ordered (law k J) := by
  intro x y
  rw [law,law,← map_sub,ContinuousLinearMap.adjoint_inner_right,map_sub]
  exact Paths.order_lift (order k) (lip k) (zero k) (J x) (J y)

end NonLocalLib.Application.E8.Pulse
