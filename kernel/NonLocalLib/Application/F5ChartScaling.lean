module

public import NonLocalLib.Application.F5ChartGraph
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Transporting a regular graph back from the enlarged ball
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.F5.Chart
open MeasureTheory Filter Topology Set Metric
open NonLocalLib.Application.F5Density Blowup Curvature FlatScale Passage
open scoped ENNReal NNReal RealInnerProductSpace Pointwise Classical

variable {n : ℕ} {s α r R a b c d t l ρ δ D M C B : ℝ} {E Ω F : Set (Space n)}
    {e x y z p q w : Space n} {i j : ℕ}
local notation "X" => Space n
local notation "vol" => (volume : Measure (Space n))
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {L : H →ₗᵢ[ℝ] Space n} {u : Space n → ℝ}
variable {y' z' : H} {f : H → ℝ} {A : H → H →L[ℝ] ℝ}

theorem scaled_derivative (hr : 0 < r) {D : H →L[ℝ] ℝ}
    (h : HasFDerivAt f D (r • y')) :
    HasFDerivAt (fun y => r⁻¹ * f (r • y)) D y' := by
  have h₁ : HasFDerivAt (fun y : H => r • y) (r • ContinuousLinearMap.id ℝ H) y' :=
    (hasFDerivAt_id y').const_smul r
  have h₂ := (h.comp y' h₁).const_mul r⁻¹
  have eq : r⁻¹ • D.comp (r • ContinuousLinearMap.id ℝ H) = D := by
    ext z
    change r⁻¹ * D (r • z) = D z
    rw [map_smul,smul_eq_mul,inv_mul_cancel_left₀ hr.ne']
  rw [eq] at h₂
  exact h₂

theorem scale_in {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    (hr : 0 < r) {y : G} (hy : ‖y‖ < R/r) : ‖r • y‖ < R := by
  rw [norm_smul,Real.norm_of_nonneg hr.le,mul_comm]
  exact (lt_div_iff₀ hr).mp hy

theorem GraphIn.return_scale (hr : 0 < r) (h : GraphIn (r • E) e L R α) :
    GraphIn E e L (R/r) α := by
  obtain ⟨f,A,K,hK,hf,hA,hg⟩ := h
  refine ⟨fun y => r⁻¹ * f (r • y),fun y => A (r • y),K*r^α,by positivity,
    fun y hy => scaled_derivative hr (hf _ (scale_in hr hy)),fun y hy z hz => ?_,fun y t ht => ?_⟩
  · have h₁ := hA _ (scale_in hr hy) _ (scale_in hr hz)
    rwa [← smul_sub,norm_smul,Real.norm_of_nonneg hr.le,
      Real.mul_rpow hr.le (norm_nonneg _),← mul_assoc] at h₁
  have eq : r • point L e y t = point L e (r • y) (r*t) := by
    rw [point,point,map_smul,smul_add,smul_smul]
  have h₁ := scale_in hr ht
  rw [eq] at h₁
  rw [← smul_mem_smul_set_iff₀ hr.ne' E,eq,hg _ _ h₁]
  constructor
  · intro h
    change t = r⁻¹ * f (r • y)
    rw [← h,inv_mul_cancel_left₀ hr.ne']
  intro h
  change t = r⁻¹ * f (r • y) at h
  rw [h,mul_inv_cancel_left₀ hr.ne']

end NonLocalLib.Application.F5.Chart
