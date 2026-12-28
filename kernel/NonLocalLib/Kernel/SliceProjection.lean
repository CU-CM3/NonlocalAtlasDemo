module

public import NonLocalLib.Kernel.SliceRegion
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.GCongr

/-! # Scalar and vector projections with a common L² estimate -/

@[expose] public section
noncomputable section
namespace NonLocalLib.Kernel.SliceLimit
open MeasureTheory Filter Topology Set Finset

open scoped ENNReal RealInnerProductSpace
variable {A B : ℝ}
variable {f : ℝ → ℝ} {a b ε M h : ℝ} {D : Set ℝ} {u v : ℝ → ℝ}
variable {ι : Type*} [MeasurableSpace ι] {μ : Measure ι}
variable {d : ℕ}
variable {e : ι → Body d} {r : ι → ℝ} {U : Set (Body d)}
variable {V : Type*} [NormedAddCommGroup V] [MeasurableSpace V]
  {w v₀ : Body d → V} {z : ℕ → Body d → V}

structure Projection (ι V : Type*) [MeasurableSpace ι] [NormedAddCommGroup V]
    [MeasurableSpace V] where
  read : ι × V → ℝ
  meas : Measurable read
  zero : ∀ i, read (i,0) = 0
  lipschitz : ∀ i x y, ‖read (i,x)-read (i,y)‖ ≤ ‖x-y‖

variable (P : Projection ι V)

theorem Projection.bound (i : ι) (x : V) : ‖P.read (i,x)‖ ≤ ‖x‖ := by
  simpa only [P.zero,sub_zero] using P.lipschitz i x 0

def Projection.sectionAt (e : ι → Body d) (w : Body d → V) (p : ι × Body d) (t : ℝ) :=
  P.read (p.1,w (point e p t))

def Projection.sequenceAt (e : ι → Body d) (z : ℕ → Body d → V) (p : ι × Body d) (n : ℕ) :=
  P.sectionAt e (z n) p

theorem Projection.section_meas (e : ι → Body d) (hw : Measurable w) (p : ι × Body d) :
    Measurable (P.sectionAt e w p) :=
  P.meas.comp (measurable_const.prodMk
    (hw.comp (show Continuous (point e p) by unfold point; fun_prop).measurable))

def Projection.mismatch (w v₀ : Body d → V) (p : ι × Body d) :=
  ‖P.read (p.1,w p.2) - P.read (p.1,v₀ p.2)‖ₑ ^ (2 : ℕ)

theorem Projection.mismatch_meas (hw : Measurable w) (hv : Measurable v₀) :
    Measurable (P.mismatch w v₀) :=
  ((P.meas.comp (measurable_fst.prodMk (hw.comp measurable_snd))).sub
    (P.meas.comp (measurable_fst.prodMk (hv.comp measurable_snd)))).eNorm.pow_const 2

theorem Projection.error_le (he : Measurable e) (h : ∀ i, ‖e i‖ = 1)
    (hU : IsOpen U) (hw : Measurable w) (hv : Measurable v₀) :
    (∫⁻ p, sectionSum U e (P.mismatch w v₀) p ∂lineMeasure μ e) ≤
      μ univ * quadratic (volume.restrict U) (w-v₀) := by
  rw [section_change he h hU (P.mismatch_meas hw hv),mul_comm,← lintegral_const]
  refine lintegral_mono fun i => lintegral_mono fun x => ?_
  exact pow_le_pow_left₀ bot_le (eNorm_le_iff_norm_le.mpr (P.lipschitz i (w x) (v₀ x))) _

#print axioms Projection.bound
#print axioms Projection.section_meas
#print axioms Projection.mismatch_meas
#print axioms Projection.error_le
end NonLocalLib.Kernel.SliceLimit
