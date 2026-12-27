module

public import NonLocalLib.Application.N16JacobiChord
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Integrability of truncated rays and variation of the lower endpoint
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.N16.Jacobi
open MeasureTheory Filter Topology Set Metric
open Real
open scoped ENNReal NNReal Classical BigOperators

open scoped Real RealInnerProductSpace
open NonLocalLib.Kernel

variable {s t a b c d w p q x y z r R δ ε : ℝ} {i j k m n : ℕ}

theorem ray_bound (hp : 0 < p) (s t b : ℝ) (hr : 0 < r) :
    ‖ray s p t b r‖ ≤ (max t 0 + b^2)^p * r^(-(1+2*s)) := by
  have ht := le_max_right t (0:ℝ)
  have h := posPow_le hp (height_le t b r) (by positivity)
  have h' := posPow_le hp (show t ≤ max t 0 + b^2 by
    linarith only [le_max_left t 0,sq_nonneg b]) (by positivity)
  rw [ray,norm_mul,Real.norm_of_nonneg (Real.rpow_nonneg hr.le _),Real.norm_eq_abs]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  exact abs_le.mpr ⟨by linarith [posPow_nn p t],by linarith [posPow_nn p (height t b r)]⟩

theorem ray_int (hs : 0 < s) (hp : 0 < p) (t b : ℝ) (he : 0 < ε) :
    IntegrableOn (ray s p t b) (Ioi ε) := by
  have hi := (integrableOn_Ioi_rpow_of_lt (a:=-(1+2*s)) (by linarith) he).const_mul
    ((max t 0 + b^2)^p)
  apply hi.mono' (((ray_cont hp s t b).mono (Ioi_subset_Ioi he.le)).aestronglyMeasurable
    measurableSet_Ioi)
  exact (ae_restrict_mem measurableSet_Ioi).mono fun _ hr => ray_bound hp _ _ _ (he.trans hr)

def response (s p t b ε : ℝ) := ∫ r in Ioi ε, ray s p t b r

theorem response_deriv (hs : 0 < s) (hp : 0 < p) (t b : ℝ) (he : 0 < ε) :
    HasDerivAt (response s p t b) (-ray s p t b ε) ε := by
  have h := ray_int hs hp t b (half_pos he)
  have hc := ray_cont hp s t b
  have ha := half_lt_self he
  have hj := (intervalIntegrable_iff_integrableOn_Ioc_of_le ha.le).mpr
    (h.mono_set Ioc_subset_Ioi_self)
  have hd := intervalIntegral.integral_hasDerivAt_right hj
    (hc.stronglyMeasurableAtFilter isOpen_Ioi _ he)
    (hc.continuousAt (isOpen_Ioi.mem_nhds he))
  apply (hd.const_sub (response s p t b (ε/2))).congr_of_eventuallyEq
  filter_upwards [lt_mem_nhds ha] with y hy
  unfold response
  rw [intervalIntegral.integral_of_le hy.le,← Ioc_union_Ioi_eq_Ioi hy.le,
    setIntegral_union (Ioc_disjoint_Ioi le_rfl) measurableSet_Ioi
      (h.mono_set Ioc_subset_Ioi_self) (h.mono_set (Ioi_subset_Ioi hy.le))]
  abel

end NonLocalLib.Application.N16.Jacobi
