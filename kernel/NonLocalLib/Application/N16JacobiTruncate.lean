module

public import NonLocalLib.Application.N16JacobiMoment
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Truncating the Euclidean fractional Laplacian by a ball
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.N16.Jacobi
open MeasureTheory Filter Topology Set Metric
open Real
open scoped ENNReal NNReal Classical BigOperators

open scoped Real RealInnerProductSpace
open NonLocalLib.Kernel Module

variable {s t a b c d w p q r R δ ε : ℝ} {i j k m n : ℕ}
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] [Nontrivial E]
variable {x y z u v : E}

local notation "S" => sphere (0 : E) 1
local notation "σ" => Measure.toSphere (volume : Measure E)
variable {f g : E → ℝ} {h : E}

def tail (n : ℕ) (s ε r : ℝ) := if ε < r then r^(-((n:ℝ)+2*s)) else (0:ℝ)

theorem jacobian (hn : 0 < n) (s : ℝ) (hr : 0 < r) :
    r^(n-1) * r^(-((n:ℝ)+2*s)) = r^(-(1+2*s)) := by
  rw [← Real.rpow_natCast,← Real.rpow_add hr,Nat.cast_sub hn,Nat.cast_one]
  ring_nf

theorem tail_int (hs : 0 < s) (he : 0 < ε) :
    Integrable (fun h : E => tail (finrank ℝ E) s ε ‖h‖) := by
  rw [integrable_fun_norm_addHaar volume (f:=tail (finrank ℝ E) s ε)]
  have hi := integrableOn_Ioi_rpow_of_lt (a:=-(1+2*s)) (by linarith) he
  have hj := (integrable_indicator_iff measurableSet_Ioi).mpr hi
  apply hj.integrableOn.congr_fun _ measurableSet_Ioi
  intro r hr
  dsimp only [tail,smul_eq_mul]
  by_cases h : ε < r
  · rw [indicator_of_mem h,ite_eq_left h,jacobian finrank_pos s hr]
  rw [indicator_of_notMem h,ite_eq_right h,mul_zero]

def integrand (s : ℝ) (f : E → ℝ) (x : E) (ε : ℝ) (h : E) :=
  (f x - f (x+h)) * tail (finrank ℝ E) s ε ‖h‖

def integralCut (s : ℝ) (f : E → ℝ) (x : E) (ε : ℝ) :=
  ∫ y in {y : E | ε < ‖x-y‖}, (f x - f y) / ‖x-y‖^((finrank ℝ E:ℝ)+2*s)

omit [Nontrivial E] in
theorem translated (s : ℝ) (f : E → ℝ) (x : E) (ε : ℝ) :
    integralCut s f x ε = ∫ h, integrand s f x ε h := by
  have hm : MeasurableSet {y : E | ε < ‖x-y‖} :=
    measurableSet_lt measurable_const (measurable_const.sub measurable_id).norm
  rw [integralCut,← integral_indicator hm,← integral_add_left_eq_self _ x]
  apply integral_congr_ae
  filter_upwards with h
  simp only [indicator,mem_ofPred_eq,sub_add_cancel_left,norm_neg,integrand,tail,
    Real.rpow_neg (norm_nonneg _),div_eq_mul_inv,mul_ite,mul_zero]

theorem weight_int (hs : 0 < s) (hp : 0 < p) (x : E) (he : 0 < ε) :
    Integrable (integrand s (weight p) x ε) := by
  have hm : Continuous (weight p : E → ℝ) :=
    (posPow_cont hp).comp (continuous_const.sub (continuous_norm.pow 2))
  have hb (y : E) : weight p y ∈ Icc (0:ℝ) 1 :=
    ⟨posPow_nn _ _,(posPow_le hp (show 1-‖y‖^2 ≤ 1 by simp) zero_le_one).trans_eq
      (Real.one_rpow _)⟩
  apply (tail_int (E:=E) hs he).bdd_mul
    ((continuous_const.sub (hm.comp (continuous_const.add continuous_id))).aestronglyMeasurable)
    (c:=1)
  filter_upwards with h
  change ‖weight p x - weight p (x+h)‖ ≤ 1
  rw [Real.norm_eq_abs,abs_le]
  constructor <;> linarith [(hb x).1,(hb x).2,(hb (x+h)).1,(hb (x+h)).2]

end NonLocalLib.Application.N16.Jacobi
