module

public import NonLocalLib.Application.F5
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Topology.MetricSpace.ProperSpace
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

open MeasureTheory Filter Topology Set Metric
open scoped RealInnerProductSpace ContDiff NNReal ENNReal

noncomputable section

namespace NonLocalLib.Application.F5

namespace Slab

abbrev Base (n : ℕ) := EuclideanSpace ℝ (Fin (n+1))
variable {n : ℕ} {ε A r : ℝ}

/-- Radial upper-test form of the minimal graph equation in n+1
horizontal dimensions. The positive denominator has been cleared. -/
def radialTests (v : Base n → ℝ) : Prop :=
  ∀ x : Base n, 0 < ‖x‖ → ‖x‖ < 1 → ∀ P D : ℝ → ℝ, ∀ d : ℝ,
    (∀ᶠ r in 𝓝 ‖x‖, HasDerivAt P (D r) r) → HasDerivAt D d ‖x‖ →
    v x = P ‖x‖ → (∀ᶠ y in 𝓝 x, v y ≤ P ‖y‖) →
    0 ≤ ‖x‖ * d + n * (1 + (D ‖x‖)^2) * D ‖x‖

def barrier (n : ℕ) (A b r : ℝ) := b - A / r^(n+1)
def slope (n : ℕ) (A r : ℝ) := ((n:ℝ)+1)*A / r^(n+2)
def amplitude (n : ℕ) (ε : ℝ) := ε * (1/4)^(n+2) / ((n:ℝ)+1)

theorem derivative (b : ℝ) (hr : 0 < r) :
    HasDerivAt (barrier n A b) (slope n A r) r := by
  have h := (((hasDerivAt_pow (n+1) r).inv (by positivity)).const_mul A).const_sub b
  simp only [Nat.add_sub_cancel,Nat.cast_add,Nat.cast_one] at h
  convert h using 1
  · funext x; simp [barrier,div_eq_mul_inv]
  unfold slope
  simp only [show n+2=n+1+1 by rfl,pow_succ r (n+1),pow_succ r n]
  field_simp

theorem second (hr : 0 < r) :
    HasDerivAt (slope n A) (-((n:ℝ)+2) * slope n A r / r) r := by
  have h := ((hasDerivAt_pow (n+2) r).inv (by positivity)).const_mul (((n:ℝ)+1)*A)
  simp only [show n+2-1=n+1 by omega,Nat.cast_add,Nat.cast_ofNat] at h
  convert h using 1
  · funext x; simp [slope,div_eq_mul_inv]
  unfold slope
  rw [show n+2=n+1+1 by rfl,pow_succ r (n+1)]
  field_simp

theorem curvature (he : 0 < ε) (he' : ((n:ℝ)+1) * ε ≤ 1) (hr : 1/4 ≤ r) :
    let D := slope n (amplitude n ε) r
    r * (-((n:ℝ)+2) * D / r) + n * (1 + D^2) * D < 0 := by
  let D := slope n (amplitude n ε) r
  have hr0 : 0 < r := by linarith
  have h₀ : 0 < D := by unfold D slope amplitude; positivity
  have h₁ : D ≤ ε := by
    unfold D slope amplitude
    rw [mul_div_cancel₀ _ (by positivity : (n:ℝ)+1 ≠ 0)]
    exact (div_le_iff₀ (by positivity)).mpr
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by norm_num) hr _) he.le)
  have h₂ : (n:ℝ) * D ≤ 1 := by
    nlinarith [mul_le_mul_of_nonneg_left h₁ (Nat.cast_nonneg n : 0 ≤ (n:ℝ))]
  have h₃ : D ≤ 1 := h₁.trans (by nlinarith [mul_nonneg (Nat.cast_nonneg n) he.le])
  have h₄ : (n:ℝ) * D^2 < 2 := by nlinarith [mul_le_mul_of_nonneg_right h₂ h₀.le]
  dsimp only
  rw [mul_div_cancel₀ _ hr0.ne']
  nlinarith only [mul_lt_mul_of_pos_right h₄ h₀]

#print axioms curvature

theorem contraction {v : Base n → ℝ} (hv : ContinuousOn v (closedBall 0 1))
    (he : 0 < ε) (he' : ((n:ℝ)+1) * ε ≤ 1)
    (ho : ∀ x, ‖x‖ ≤ 1 → v x ≤ ε) (hi : ∀ x, ‖x‖ ≤ 1/4 → v x ≤ ε/2)
    (h : radialTests v) (x : Base n) (hx : ‖x‖ ≤ 1/2) :
    v x ≤ ε - amplitude n ε := by
  let A := amplitude n ε
  let r : ℝ := 1/4
  have hA : 0 < A := by unfold A amplitude; positivity
  have hm : A / r^(n+1) = ε * r / ((n:ℝ)+1) := by
    change ε * r^(n+2) / ((n:ℝ)+1) / r^(n+1) = _
    have hr : 0 < r := by unfold r; norm_num
    rw [pow_succ r (n+1)]
    field_simp
  have hl : A / r^(n+1) ≤ ε/2 := by
    rw [hm]
    apply (div_le_iff₀ (by positivity)).mpr
    unfold r
    nlinarith [mul_nonneg (Nat.cast_nonneg n) he.le]
  have hA' : A ≤ ε/2 :=
    le_trans (le_div_self hA.le (by unfold r; positivity)
      (pow_le_one₀ (by unfold r; norm_num) (by unfold r; norm_num))) hl
  by_cases hl' : ‖x‖ ≤ r
  · exact (hi x hl').trans (by change ε/2 ≤ ε - A; linarith)
  have hx' : r < ‖x‖ := lt_of_not_ge hl'
  have h₂ : 2 * A ≤ A / ‖x‖^(n+1) := by
    have hrx : 0 < ‖x‖ := lt_trans (by unfold r; norm_num) hx'
    rw [le_div_iff₀ (by positivity)]
    have hp : ‖x‖^(n+1) ≤ 1/2 :=
      (pow_le_of_le_one (norm_nonneg _) (by linarith : ‖x‖ ≤ 1) (by omega : n+1 ≠ 0)).trans hx
    nlinarith [mul_le_mul_of_nonneg_left hp hA.le]
  let S := closedBall (0:Base n) 1 ∩ {z | r ≤ ‖z‖}
  have hS : IsCompact S := (isCompact_closedBall _ _).inter_right
    (isClosed_le continuous_const continuous_norm)
  have hmem : x ∈ S := ⟨mem_closedBall_zero_iff.mpr (by linarith),hx'.le⟩
  let P := fun z : Base n => barrier n A (ε + A) ‖z‖
  have hp : ContinuousOn P S := by
    apply continuousOn_const.sub
    refine continuousOn_const.div (continuous_norm.pow _).continuousOn ?_
    intro z hz
    have hrz : 0 < ‖z‖ := lt_of_lt_of_le (by unfold r; norm_num) hz.2
    exact (pow_pos hrz _).ne'
  obtain ⟨z,hz,hmax⟩ := hS.exists_isMaxOn ⟨_,hmem⟩
    ((hv.mono inter_subset_left).sub hp)
  by_contra! bad
  have hzx : v x - P x ≤ v z - P z := hmax hmem
  have hpos : 0 < v z - P z := by
    change ε - A < v x at bad
    unfold P barrier at hzx ⊢
    linarith
  have hz₀ : r < ‖z‖ := by
    refine lt_of_le_of_ne hz.2 ?_
    intro heq
    have hv' := hi z heq.ge
    unfold P barrier at hpos
    rw [← heq] at hpos
    linarith
  have hz₁ : ‖z‖ < 1 := by
    have hu := mem_closedBall_zero_iff.mp hz.1
    refine lt_of_le_of_ne hu ?_
    intro heq
    have hv' := ho z hu
    unfold P barrier at hpos
    simp only [heq,one_pow,div_one] at hpos
    linarith
  let b := ε + A + (v z - P z)
  have hz' : 0 < ‖z‖ := lt_trans (by unfold r; norm_num) hz₀
  have hc := h z hz' hz₁ (barrier n A b) (slope n A)
    _ (by filter_upwards [lt_mem_nhds hz'] with t ht; exact derivative _ ht)
    (second hz') (by unfold barrier b P; unfold barrier; ring)
    (by
      filter_upwards [continuous_norm.continuousAt.eventually (lt_mem_nhds hz₀),
        continuous_norm.continuousAt.eventually (gt_mem_nhds hz₁)] with y hy hy'
      have hzy : v y - P y ≤ v z - P z :=
        hmax ⟨mem_closedBall_zero_iff.mpr hy'.le,hy.le⟩
      unfold b
      unfold P barrier at hzy ⊢
      linarith)
  exact (curvature he he' hz₀.le).not_ge hc

-- claim: F5-t6-4@1
/-- Theorem 6.4, p. 14, a conditional Harnack step for a graphical
boundary. Given the radial viscosity inequalities for the minimal
surface equation and an initial two-sided improvement on the inner
quarter-ball, propagate a uniform improvement to the whole half-ball.
The proof constructs a strict radial barrier and excludes first
contact in the annulus. Obtaining a graph, the viscosity inequalities
and the initial improvement from minimality remains open. -/
theorem improveSlab (n : ℕ) :
    ∃ ν : ℝ, ν ∈ Ioo (0:ℝ) 1 ∧ ∀ (v : Base n → ℝ) (ε : ℝ),
      ContinuousOn v (closedBall 0 1) → 0 < ε → ((n:ℝ)+1) * ε ≤ 1 →
      (∀ x, ‖x‖ ≤ 1 → |v x| ≤ ε) → (∀ x, ‖x‖ ≤ 1/4 → |v x| ≤ ε/2) →
      radialTests v → radialTests (-v) →
      ∀ x, ‖x‖ ≤ 1/2 → |v x| ≤ (1-ν) * ε := by
  let ν := (1/4:ℝ)^(n+2) / ((n:ℝ)+1)
  have hν : ν < 1 := by
    unfold ν
    rw [div_lt_iff₀ (by positivity)]
    have hp : (1/4:ℝ)^(n+2) < 1 :=
      pow_lt_one₀ (by norm_num) (by norm_num) (by omega)
    linarith [Nat.cast_nonneg (α:=ℝ) n]
  refine ⟨ν,⟨by unfold ν; positivity,hν⟩,?_⟩
  intro v ε hv he he' ho hi hp hn x hx
  rw [show (1-ν)*ε = ε - amplitude n ε by unfold ν amplitude; ring]
  apply abs_le.mpr
  constructor
  · have h := contraction (v:=-v) hv.neg he he'
      (fun y hy => (neg_le_abs _).trans (ho y hy))
      (fun y hy => (neg_le_abs _).trans (hi y hy)) hn x hx
    exact neg_le.mpr h
  · exact contraction hv he he'
      (fun y hy => (le_abs_self _).trans (ho y hy))
      (fun y hy => (le_abs_self _).trans (hi y hy)) hp x hx

#print axioms improveSlab

end Slab

end NonLocalLib.Application.F5
