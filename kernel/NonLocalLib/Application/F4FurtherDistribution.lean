module

public import NonLocalLib.Application.F4FurtherIteration
public import NonLocalLib.Application.F4FurtherScaling
public import NonLocalLib.Application.F4FurtherPoint
public import NonLocalLib.Kernel.LevelDecay
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# F4, a uniform viscosity distribution bound

All constants are fixed before the order σ, the function and the
threshold are chosen. A tilted Gaussian supplies the density estimate.
The level-set iteration takes place inside the original unit ball.
-/

@[expose] public section
noncomputable section

namespace NonLocalLib.Application.F4.Weak
open MeasureTheory Set Filter Topology Metric Module
open scoped RealInnerProductSpace ContDiff Classical
open Viscosity

variable {n : ℕ}
local notation "X" => Space n
local notation "vol" => (volume : Measure (Space n))


open NonLocalLib.Kernel

variable {a b σ s C d M r h : ℝ} {u : Space n → ℝ}

theorem Supersolution.reach (hu : Supersolution a b σ C 2 u)
    (hC : C ≤ 1) (hσ : 0 < σ)
    (hp : ∀ v : X → ℝ, Supersolution a b σ 1 12 v →
      (∃ z, ‖z‖ ≤ 11 ∧ v z ≤ 1) → d ≤ volume.real (low v M)) : Reach u M d := by
  rintro h hh y r hr hr' hd ⟨z,hz,hz'⟩
  have hh' : 0 < h := by linarith
  have hdom : ∀ z ∈ ball (0:X) 12, y+r • z ∈ ball (0:X) 2 := by
    intro w hw
    apply hd
    rw [mem_closedBall,dist_eq_norm,add_sub_cancel_left,norm_smul,Real.norm_of_nonneg hr.le,
      mul_comm (12:ℝ)]
    exact mul_le_mul_of_nonneg_left (by simpa using (mem_ball.mp hw).le) hr.le
  have hcost : r^σ*h⁻¹*C ≤ 1 := by
    have h1 := Real.rpow_le_one hr.le hr' hσ.le
    refine le_trans (mul_le_of_le_one_right (by positivity) hC) ?_
    rw [← div_eq_mul_inv,div_le_one hh']
    exact h1.trans hh
  have hv := hu.scale hr (inv_pos.mpr hh') hdom hcost
  have hx : ‖r⁻¹ • (z-y)‖ ≤ 11 := by
    rw [norm_smul,Real.norm_of_nonneg (by positivity),← dist_eq_norm,← div_eq_inv_mul,
      div_le_iff₀ hr]
    exact hz
  have hz'' : atScale u y r h⁻¹ (r⁻¹ • (z-y)) ≤ 1 := by
    rw [atScale,scale_onto hr,← div_eq_inv_mul,div_le_one hh']
    exact hz'
  have hm := mul_le_mul_of_nonneg_left (hp _ hv ⟨_,hx,hz''⟩) (pow_nonneg hr.le n)
  rw [low, scale_sublevel hr (inv_pos.mpr hh') y hu.data,div_inv_eq_mul,mul_comm _ d] at hm
  exact hm

-- claim: F4-t10-3@1
/-- Theorem 10.3, PDF p. 31. The unit right-hand side is allowed, so
this also applies with any smaller normalized threshold ε₀. -/
theorem unit_weak_harnack (n : ℕ) [NeZero n] (ha : 0 < a) (hab : a ≤ b) (hs : 0 < s) :
    ∃ K > (0:ℝ), ∃ ε > (0:ℝ), ∀ σ ∈ Ico s 2, ∀ C : ℝ, C ≤ 1 →
      ∀ u : Space n → ℝ, Supersolution a b σ C 2 u → u 0 ≤ 1 →
      ∀ t : ℝ, 0 < t → Pucci.tail u 1 t ≤ K*t^(-ε) := by
  obtain ⟨M,hM,d,hd,hp⟩ := point_to_measure n ha hab hs
  let ε := Pucci.exponent M (ratio n d)
  have hε : 0 < ε := Pucci.exponent_pos hM (ratio_mem n hd)
  have hM' : 0 < M := by linarith
  have hv := V_pos n
  refine ⟨V n*M^ε,by positivity,ε,hε,?_⟩
  intro σ hσ C hC u hu hz t ht
  have hreach := hu.reach hC (hs.trans_le hσ.1) (hp σ hσ)
  exact Pucci.tail_of_geometric (Pucci.tail_antitone u 1) hv.le
    (fun t => Pucci.tail_le u 1 t) hM (ratio_mem n hd)
    (geometric_levels hu.lsc hz hM hd hreach) ht

#print axioms unit_weak_harnack

-- claim: F4-t10-4@1
/-- Theorem 10.4, PDF p. 32. The constants are uniform in the radius
and the order. A positive offset covers zero source and zero center
value without a nonvanishing normalization hypothesis. -/
theorem weak_harnack (n : ℕ) [NeZero n] (ha : 0 < a) (hab : a ≤ b) (hs : 0 < s) :
    ∃ K > (0:ℝ), ∃ ε > (0:ℝ), ∀ σ ∈ Ico s 2, ∀ r > (0:ℝ), ∀ C : ℝ, 0 ≤ C →
      ∀ u : Space n → ℝ, Supersolution a b σ C (2*r) u →
      ∀ t : ℝ, 0 < t → Pucci.tail u r t ≤ K*r^n*(u 0 + C*r^σ)^ε*t^(-ε) := by
  obtain ⟨K,hK,ε,hε,hunit⟩ := unit_weak_harnack n ha hab hs
  refine ⟨K,hK,ε,hε,?_⟩
  intro σ hσ r hr C hC u hu t ht
  let A := u 0 + C*r^σ
  have hA : 0 ≤ A := add_nonneg (hu.nonneg 0) (mul_nonneg hC (Real.rpow_nonneg hr.le σ))
  have hlim : Tendsto (fun τ : ℝ => K*r^n*(A+τ)^ε*t^(-ε)) (𝓝[>] 0)
      (𝓝 (K*r^n*A^ε*t^(-ε))) := by
    have hlin : Tendsto (fun τ : ℝ => A+τ) (𝓝[>] 0) (𝓝 A) := by
      simpa using (tendsto_const_nhds (x := A)).add
        (tendsto_id.mono_left nhdsWithin_le_nhds : Tendsto id (𝓝[>] (0 : ℝ)) (𝓝 0))
    exact (tendsto_const_nhds.mul (hlin.rpow_const (Or.inr hε.le))).mul tendsto_const_nhds
  apply ge_of_tendsto hlim
  filter_upwards [self_mem_nhdsWithin] with τ hτ
  have hτ' : 0 < τ := hτ
  have hh := add_pos_of_nonneg_of_pos hA hτ'
  have hdom : ∀ z ∈ ball (0:Space n) 2, 0+r • z ∈ ball (0:Space n) (2*r) := by
    intro z hz
    rw [zero_add,mem_ball,dist_zero_right,norm_smul,Real.norm_of_nonneg hr.le,mul_comm]
    exact mul_lt_mul_of_pos_right (by simpa using hz) hr
  have hcost : r^σ*(A+τ)⁻¹*C ≤ 1 := by
    rw [mul_right_comm,← div_eq_mul_inv,div_le_one hh]
    unfold A
    linarith [hu.nonneg 0]
  have hv := hu.scale hr (inv_pos.mpr hh) hdom hcost
  have hz : atScale u 0 r (A+τ)⁻¹ 0 ≤ 1 := by
    rw [atScale,smul_zero,add_zero,← div_eq_inv_mul,div_le_one hh]
    exact le_trans (le_add_of_nonneg_right (mul_nonneg hC (Real.rpow_nonneg hr.le σ)))
      (le_add_of_nonneg_right hτ'.le)
  have hl := hunit σ hσ 1 le_rfl _ hv hz _ (mul_pos (inv_pos.mpr hh) ht)
  have he : Pucci.tail u r t = r^n * Pucci.tail (atScale u 0 r (A+τ)⁻¹) 1 ((A+τ)⁻¹*t) :=
    (scale_superlevel hr (inv_pos.mpr hh) 0 hu.data t).symm
  rw [he]
  refine (mul_le_mul_of_nonneg_left hl (pow_nonneg hr.le n)).trans_eq ?_
  rw [Real.mul_rpow (by positivity : 0 ≤ (A+τ)⁻¹) ht.le,Real.inv_rpow hh.le,
    Real.rpow_neg hh.le,inv_inv]
  ring

#print axioms weak_harnack

end NonLocalLib.Application.F4.Weak
