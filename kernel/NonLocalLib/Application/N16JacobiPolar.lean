module

public import NonLocalLib.Application.N16JacobiTruncate
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Opposite rays in Euclidean polar coordinates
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

omit [MeasurableSpace E] [BorelSpace E] in
theorem one_direction (s p : ℝ) (x ω : E) (hw : ‖ω‖ = 1)
    (hr : 0 < r) :
    r^(finrank ℝ E-1) * integrand s (weight p) x ε (r • ω) =
      (Ioi ε).indicator (ray s p (1-‖x‖^2) (-⟪x,ω⟫)) r := by
  have hh : 1-‖x+r • ω‖^2 = height (1-‖x‖^2) (-⟪x,ω⟫) r := by
    rw [norm_add_sq_real,real_inner_smul_right,norm_smul,hw,mul_one,Real.norm_of_nonneg hr.le]
    unfold height
    ring
  rw [integrand,tail,norm_smul,hw,mul_one,Real.norm_of_nonneg hr.le]
  by_cases h : ε < r
  · rw [ite_eq_left h,indicator_of_mem h,ray,weight,weight,hh,
      mul_left_comm _ _ (r^(-((finrank ℝ E:ℝ)+2*s))),jacobian finrank_pos s hr]
    rfl
  rw [ite_eq_right h,indicator_of_notMem h,mul_zero,mul_zero]

theorem polar (hs : 0 < s) (hp : 0 < p) (x : E) (he : 0 < ε) :
    2*integralCut s (weight p) x ε = ∫ ω : S,
      ∫ r in Ioi ε, both s p (1-‖x‖^2) ⟪x,ω.val⟫ r ∂volume ∂σ := by
  let f := integrand s (weight p) x ε
  let g := fun h => f h + f (-h)
  have hi := weight_int hs hp x he
  have hg : Integrable g := hi.add hi.comp_neg
  have hh : 2*integralCut s (weight p) x ε = ∫ h, g h := by
    rw [translated,two_mul]
    unfold g f
    rw [integral_add hi hi.comp_neg,integral_neg_eq_self]
  rw [hh,Angular.polar volume g hg]
  apply integral_congr_ae
  filter_upwards with ω
  have hω := mem_sphere_zero_iff_norm.mp ω.property
  have he' : Ioi 0 ∩ Ioi ε = Ioi ε := inter_eq_right.mpr (Ioi_subset_Ioi he.le)
  conv_rhs => rw [← he',← setIntegral_indicator measurableSet_Ioi]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro r hr
  dsimp only [g,f]
  rw [mul_add,← smul_neg,one_direction s p x ω.val hω hr,
    one_direction s p x (-ω.val) (by rwa [norm_neg]) hr,inner_neg_right,neg_neg]
  by_cases h : r ∈ Ioi ε
  · simp only [indicator_of_mem h,both,add_comm]
  simp only [indicator_of_notMem h,add_zero]

end NonLocalLib.Application.N16.Jacobi
