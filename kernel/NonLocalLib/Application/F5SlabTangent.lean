module

public import NonLocalLib.Application.F5SlabThreshold
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Module

/-!
# F5, arbitrarily flat scales at an interior contact
-/

@[expose] public section
noncomputable section

namespace NonLocalLib.Application.F5.ClassicalArea
open MeasureTheory Set Filter Topology Metric Module
open scoped RealInnerProductSpace ContDiff Classical

variable {n : ℕ}
local notation "X" => Space n
local notation "vol" => (volume : Measure (Space n))


variable {E F Ω : Set (Space n)} {x y z e v h p : Space n}
  {U V W : Space n → Space n} {f g q : Space n → ℝ}
  {A B C D L P M R r s t a c d ε δ η : ℝ}
  {b : OrthonormalBasis (Fin n) ℝ (Space n)}

variable {K G I : Set (Space n)}
open NonLocalLib.Application.F5Density (Boundary)

theorem tangent_height (hp : 0 < dist y x) (hc : ball y (dist y x) ⊆ E) :
    ∃ e : X, ‖e‖ = 1 ∧ ∃ B > (0:ℝ),
      ∀ r > (0:ℝ), ∀ z ∈ closedBall x r, z ∉ interior E → -(B*r^2) < height x e z := by
  let e := (dist y x)⁻¹ • (x-y)
  have hu : ‖e‖ = 1 := by
    unfold e
    rw [norm_smul_of_nonneg (by positivity),← dist_eq_norm,dist_comm x y,
      inv_mul_cancel₀ hp.ne']
  refine ⟨e,hu,(dist y x)⁻¹,by positivity,?_⟩
  intro r hr z hz h
  have ht : dist y x ≤ dist z y := le_of_not_gt fun h' =>
    h (interior_maximal hc isOpen_ball (mem_ball.mpr h'))
  have heq : dist z y ^ 2 = dist z x ^ 2 + 2*⟪x-y,z-x⟫ + dist y x ^ 2 := by
    rw [dist_eq_norm z y,show z-y = x-y + (z-x) by abel,norm_add_sq_real,
      dist_eq_norm z x,dist_comm y x,dist_eq_norm x y]
    ring
  rw [height,show e = (dist y x)⁻¹ • (x-y) from rfl,real_inner_smul_left,← mul_neg]
  apply (mul_lt_mul_iff_right₀ (inv_pos.mpr hp)).mpr
  linarith [pow_le_pow_left₀ dist_nonneg (mem_closedBall.mp hz) 2,
    pow_le_pow_left₀ hp.le ht 2,sq_pos_of_pos hr]

theorem tangent_flat [NeZero n] (m : Approx b Ω E) (he : MeasurableSet E)
    (hrep : Representative Ω E) (hR : 0 < R) (ho : closedBall x R ⊆ Ω)
    (hp : 0 < dist y x) (hc : ball y (dist y x) ⊆ E) (hd : δ ∈ Ioo (0:ℝ) 1) :
    ∃ v : X, ‖v‖ = 1 ∧ ∃ r ∈ Ioc (0:ℝ) R, Flat E x v r δ := by
  obtain ⟨e,hu,B,hB,hh⟩ := tangent_height hp hc
  refine ⟨e,hu,?_⟩
  by_contra! hn
  have hδ : δ/8 ∈ Ioc (0:ℝ) 1 := ⟨by linarith [hd.1],by linarith [hd.2]⟩
  refine m.no_spikes (x:=x) he hrep hB hδ hu ?_
  filter_upwards [Ioo_mem_nhdsGT (half_pos hR),Ioo_mem_nhdsGT
    (div_pos hd.1 (show 0 < 8*B by positivity))] with r hr hs
  refine ⟨(closedBall_subset_closedBall (by linarith [hr.2])).trans ho,
    fun z hz h => hh r hr.1 z hz (fun h' => h (interior_subset h')),?_⟩
  have hn' := hn (r/8) ⟨by linarith [hr.1],by linarith [hr.1,hr.2]⟩
  unfold Flat at hn'
  push Not at hn'
  obtain ⟨z,hz,hze,hz'⟩ := hn'
  have h₁ := hh r hr.1 z (closedBall_subset_closedBall (by linarith [hr.1]) hz) hze.2
  have h₂ := mul_lt_mul_of_pos_right ((lt_div_iff₀ (by positivity : 0 < 8*B)).mp hs.2) hr.1
  refine ⟨z,hze,closedBall_subset_ball (by linarith [hr.1]) hz,?_⟩
  rcases lt_abs.mp hz' with h|h <;> linarith

#print axioms tangent_flat

end NonLocalLib.Application.F5.ClassicalArea
