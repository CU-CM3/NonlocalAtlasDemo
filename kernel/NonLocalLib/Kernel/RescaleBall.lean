module
public import NonLocalLib.Kernel.StressLimit
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Blowing up a Euclidean ball and its normalized integral
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Kernel.BondPassage
open MeasureTheory Filter Topology Set Metric
open scoped ENNReal NNReal RealInnerProductSpace
open NonLocalLib.Kernel.SliceLimit
variable {f p J : ℝ → ℝ} {a b s t r C B K M ε η : ℝ} {m : ℕ}
variable {d : ℕ} {U : Set (Body d)} {δ : ℕ → ℝ}
  {q x ξ : Body d} {G : Body d → Body d} {w : Body d → ℝ}
  {μ : Measure (Body d)}
open Module
open scoped Pointwise

theorem rescale_ball (he : 0 < ε) (F : Body d → ℝ) (x : Body d) :
    (∫ ξ in ball (0:Body d) 1, F (x + ε • ξ)) =
      volume.real (ball (0:Body d) 1) * (⨍ y in ball x ε, F y) := by
  have hpre : (fun y => x+y) ⁻¹' ball x ε = ball 0 ε := by
    ext y
    simp [Metric.mem_ball,dist_eq_norm]
  have ht := (measurePreserving_add_left volume x).restrict_preimage
    (s := ball x ε) measurableSet_ball
  rw [hpre] at ht
  have h := ht.integral_comp (MeasurableEquiv.addLeft x).measurableEmbedding F
  have hB : 0 < volume.real (ball (0:Body d) 1) :=
    ENNReal.toReal_pos (measure_ball_pos volume 0 (by norm_num)).ne' measure_ball_lt_top.ne
  have hb : volume.real (ball x ε) =
      ε ^ finrank ℝ (Body d) * volume.real (ball (0:Body d) 1) := by
    rw [measureReal_def,Measure.addHaar_ball_of_pos volume _ he,
      ENNReal.toReal_mul,ENNReal.toReal_ofReal (by positivity)]
    rfl
  rw [Measure.setIntegral_comp_smul_of_pos volume (fun y => F (x+y)) _ he,
    smul_unitBall he.ne',Real.norm_of_nonneg he.le,h,smul_eq_mul,setAverage_eq,hb,smul_eq_mul]
  field_simp

#print axioms rescale_ball

end NonLocalLib.Kernel.BondPassage
