module

public import NonLocalLib.Application.C7InteriorBounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# C7 · A region of uniformly strong, nonzero bonds inside the horizon
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.C7.Interior
open MeasureTheory Filter Topology Set Metric
open Real
open scoped ENNReal NNReal Classical BigOperators

open scoped RealInnerProductSpace
open C7Weighted C7Tripods C7Tails

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

open C7Fubini

variable {s r a b : ℝ} {k : E → ℝ} {u v : Fields E E} {Ω Λ : Set E}


omit [BorelSpace E] [FiniteDimensional ℝ E] in
theorem Law.zone (K : Law s b k) :
    ∃ (w : E) (ρ t q : ℝ), 0 < ρ ∧ 0 < t ∧ 0 < q ∧
      ∀ z ∈ ball w ρ, t ≤ ‖z‖ ∧ q ≤ k z := by
  obtain ⟨Λ,a,r,hΛ,ha,hr,H⟩ := K.lower
  obtain ⟨w,ρ,hw⟩ := sector hΛ
  obtain ⟨t,ht,htr⟩ : ∃ t : ℝ, 0 < t ∧ (r = 0 ∨ 5*t < r) := by
    rcases hr.eq_or_lt with he|he
    · exact ⟨1,one_pos,Or.inl he.symm⟩
    exact ⟨r/8,by positivity,Or.inr (by linarith)⟩
  refine ⟨t • w,ρ*t,t,a * (1 / (5*t)^power E s),mul_pos hw.pos ht,ht,by positivity,?_⟩
  intro z hz
  rw [mem_ball,dist_eq_norm] at hz
  have hc : z ∈ Λ := hw.cone t ht z (by nlinarith [hw.pos])
  have hz' : |‖z‖-4*t| ≤ t := by
    have h := abs_norm_sub_norm_le z (t • w)
    rw [norm_smul,hw.axis,Real.norm_of_nonneg ht.le,mul_comm t] at h
    exact h.trans (hz.le.trans (mul_le_of_le_one_left ht.le (by linarith [hw.size])))
  have hlo : t ≤ ‖z‖ := by linarith [(abs_le.mp hz').1]
  have hup : ‖z‖ ≤ 5*t := by linarith [(abs_le.mp hz').2]
  refine ⟨hlo,le_trans ?_ (H z hc (htr.imp_right fun h => hup.trans_lt h))⟩
  have hp : 0 ≤ power E s := by have := K.pos; unfold power; positivity
  have hn := ht.trans_le hlo
  exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_left zero_le_one
    (Real.rpow_pos_of_pos hn _) (Real.rpow_le_rpow hn.le hup hp)) ha.le

omit [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] in
theorem steps (R : ℝ) {t : ℝ} (ht : 0 < t) :
    ∃ n : ℕ, 0 < (n:ℝ) ∧ ∀ z : E, t ≤ ‖z‖ → 2*R ≤ ‖n • z‖ := by
  obtain ⟨n,hn⟩ := exists_nat_gt (max 0 (2*R/t))
  have h := (le_max_left _ _).trans_lt hn
  refine ⟨n,h,fun z hz => ?_⟩
  rw [← Nat.cast_smul_eq_nsmul ℝ,norm_smul, Real.norm_of_nonneg h.le]
  exact ((div_lt_iff₀ ht).mp ((le_max_right _ _).trans_lt hn)).le.trans
    (mul_le_mul_of_nonneg_left hz h.le)

end NonLocalLib.Application.C7.Interior
