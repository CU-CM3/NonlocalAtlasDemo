module

public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Kinetic energy and uniform time regularity

For a second-order evolution with a differentiable potential along its
trajectory, the equation identifies the derivative of total energy with
external power. The regularized quantity √(1 + 2 E) has a bound independent
of the size of the potential gradient. This permits a family of potentials
to become stiff as an interaction horizon shrinks.
-/

@[expose] public section

open Set
open scoped RealInnerProductSpace

noncomputable section

namespace NonLocalLib.Kernel.Trajectory

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {ρ T B C : ℝ} {b u v a g : ℝ → H} {P : H → ℝ}

/-- Data along a classical trajectory. The potential only has to be
nonnegative and Fréchet differentiable at the attained states. -/
structure Motion (ρ T : ℝ) (b : ℝ → H) (P : H → ℝ) (u v a g : ℝ → H) : Prop where
  velocity : ∀ t ∈ Icc 0 T, HasDerivWithinAt u (v t) (Icc 0 T) t
  acceleration : ∀ t ∈ Icc 0 T, HasDerivWithinAt v (a t) (Icc 0 T) t
  gradient : ∀ t ∈ Icc 0 T, HasFDerivAt P (innerSL ℝ (g t)) (u t)
  equation : ∀ t ∈ Icc 0 T, g t + ρ • a t = b t
  nonneg : ∀ t ∈ Icc 0 T, 0 ≤ P (u t)

/-- Total potential and kinetic energy at time t. -/
def total (ρ : ℝ) (P : H → ℝ) (u v : ℝ → H) (t : ℝ) : ℝ :=
  P (u t) + ρ / 2 * ‖v t‖ ^ 2

/-- Smooth positive regularization, including at a zero-energy state. -/
def amplitude (ρ : ℝ) (P : H → ℝ) (u v : ℝ → H) (t : ℝ) : ℝ :=
  √(1 + 2 * total ρ P u v t)

namespace Motion

variable (m : Motion ρ T b P u v a g)
include m

theorem power {t : ℝ} (ht : t ∈ Icc 0 T) :
    HasDerivWithinAt (total ρ P u v) ⟪b t, v t⟫ (Icc 0 T) t := by
  have h := (m.gradient t ht).comp_hasDerivWithinAt t (m.velocity t ht)
  have hk := (m.acceleration t ht).norm_sq.const_mul (ρ / 2)
  have he : ⟪b t, v t⟫ = (innerSL ℝ (g t)) (v t) + ρ / 2 * (2 * ⟪v t, a t⟫) := by
    rw [← m.equation t ht, inner_add_left, real_inner_smul_left, real_inner_comm (v t) (a t)]
    change ⟪g t, v t⟫ + ρ * ⟪v t, a t⟫ =
      ⟪g t, v t⟫ + ρ / 2 * (2 * ⟪v t, a t⟫)
    ring
  rw [he]
  exact h.add hk

/-- Subtracting the load potential exposes the derivative of the load
with a minus sign. The interval includes the initial endpoint. -/
theorem work_balance {db : ℝ → H}
    (hb : ∀ t ∈ Icc 0 T, HasDerivWithinAt b (db t) (Icc 0 T) t)
    (hd : ContinuousOn db (Icc 0 T)) {t : ℝ} (ht : t ∈ Icc 0 T) :
    total ρ P u v t - ⟪b t, u t⟫ =
      (total ρ P u v 0 - ⟪b 0, u 0⟫) - ∫ r in (0 : ℝ)..t, ⟪db r, u r⟫ := by
  let F := fun s => total ρ P u v s - ⟪b s, u s⟫
  have hF (s : ℝ) (hs : s ∈ Icc 0 T) :
      HasDerivWithinAt F (-⟪db s, u s⟫) (Icc 0 T) s := by
    have h := (m.power hs).sub ((hb s hs).inner ℝ (m.velocity s hs))
    rw [show ⟪b s, v s⟫ - (⟪b s, v s⟫ + ⟪db s, u s⟫) = -⟪db s, u s⟫ by ring] at h
    exact h
  have hc : ContinuousOn F (Icc 0 T) :=
    fun s hs => (hF s hs).continuousWithinAt
  have hu : ContinuousOn u (Icc 0 T) :=
    fun s hs => (m.velocity s hs).continuousWithinAt
  have hsub : Icc 0 t ⊆ Icc 0 T := Icc_subset_Icc_right ht.2
  have hi : (∫ s in (0 : ℝ)..t, -⟪db s, u s⟫) = F t - F 0 := by
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht.1 (hc.mono hsub) ?_ ?_
    · intro s hs
      exact (hF s (hsub (Ioo_subset_Icc_self hs))).hasDerivAt
        (Icc_mem_nhds hs.1 (hs.2.trans_le ht.2))
    · apply ContinuousOn.intervalIntegrable
      rw [uIcc_of_le ht.1]
      exact ((hd.inner hu).neg).mono hsub
  rw [intervalIntegral.integral_neg] at hi
  change F t = F 0 - _
  linarith

theorem total_nonneg (hρ : 0 < ρ) {t : ℝ} (ht : t ∈ Icc 0 T) :
    0 ≤ total ρ P u v t :=
  add_nonneg (m.nonneg t ht) (mul_nonneg (by positivity) (sq_nonneg _))

theorem velocity_le (hρ : 0 < ρ) {t : ℝ} (ht : t ∈ Icc 0 T) :
    √ρ * ‖v t‖ ≤ amplitude ρ P u v t := by
  apply Real.le_sqrt_of_sq_le
  rw [mul_pow, Real.sq_sqrt hρ.le]
  unfold total
  linarith [m.nonneg t ht]

theorem amplitude_deriv (hρ : 0 < ρ) {t : ℝ} (ht : t ∈ Icc 0 T) :
    HasDerivWithinAt (amplitude ρ P u v)
      (2 * ⟪b t, v t⟫ / (2 * amplitude ρ P u v t)) (Icc 0 T) t := by
  have ht' : 0 < 1 + 2 * total ρ P u v t := by linarith [m.total_nonneg hρ ht]
  exact (((m.power ht).const_mul 2).const_add 1).sqrt ht'.ne'

/-- Cauchy–Schwarz cancels the velocity factor against the denominator. -/
theorem amplitude_rate (hρ : 0 < ρ) {t : ℝ} (ht : t ∈ Icc 0 T) (hb : ‖b t‖ ≤ B) :
    ‖2 * ⟪b t, v t⟫ / (2 * amplitude ρ P u v t)‖ ≤ B / √ρ := by
  have hp : 0 < amplitude ρ P u v t :=
    Real.sqrt_pos_of_pos (by linarith [m.total_nonneg hρ ht])
  have hB := (norm_nonneg _).trans hb
  have hr := Real.sqrt_pos_of_pos hρ
  rw [Real.norm_eq_abs, abs_div, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2),
    abs_of_pos (by positivity : 0 < 2 * amplitude ρ P u v t), div_le_div_iff₀ (by positivity) hr]
  calc
    _ ≤ 2 * (B * ‖v t‖) * √ρ := by
      gcongr
      exact (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right hb (norm_nonneg _))
    _ = B * (2 * (√ρ * ‖v t‖)) := by ring
    _ ≤ _ := by gcongr; exact m.velocity_le hρ ht

theorem amplitude_bound (hρ : 0 < ρ) (hb : ∀ t ∈ Icc 0 T, ‖b t‖ ≤ B)
    {t : ℝ} (ht : t ∈ Icc 0 T) :
    amplitude ρ P u v t ≤ amplitude ρ P u v 0 + B / √ρ * t := by
  have hz : (0 : ℝ) ∈ Icc 0 T := ⟨le_rfl, ht.1.trans ht.2⟩
  have hm := (convex_Icc (0 : ℝ) T).norm_image_sub_le_of_norm_hasDerivWithin_le
    (f' := fun s => 2 * ⟪b s, v s⟫ / (2 * amplitude ρ P u v s))
    (fun _ hs => m.amplitude_deriv hρ hs)
    (fun s hs => m.amplitude_rate hρ hs (hb s hs)) hz ht
  rw [Real.norm_eq_abs, Real.norm_eq_abs, sub_zero, abs_of_nonneg ht.1] at hm
  linarith [(le_abs_self _).trans hm]

theorem energy_bound (hρ : 0 < ρ) (hb : ∀ t ∈ Icc 0 T, ‖b t‖ ≤ B)
    (h0 : total ρ P u v 0 ≤ C) {t : ℝ} (ht : t ∈ Icc 0 T) :
    total ρ P u v t ≤ (√(1 + 2 * C) + B / √ρ * T) ^ 2 / 2 := by
  have hB := (norm_nonneg _).trans (hb t ht)
  have hA : amplitude ρ P u v t ≤ √(1 + 2 * C) + B / √ρ * T :=
    (m.amplitude_bound hρ hb ht).trans
      (add_le_add (Real.sqrt_le_sqrt (by linarith))
        (mul_le_mul_of_nonneg_left ht.2 (by positivity)))
  have hsq := pow_le_pow_left₀ (Real.sqrt_nonneg _) hA 2
  rw [Real.sq_sqrt (by linarith [m.total_nonneg hρ ht])] at hsq
  linarith

theorem time_bound (hρ : 0 < ρ) (he : ∀ t ∈ Icc 0 T, total ρ P u v t ≤ C)
    {s t : ℝ} (hs : s ∈ Icc 0 T) (ht : t ∈ Icc 0 T) :
    ‖u t - u s‖ ≤ √(2 * C / ρ) * |t - s| := by
  have hv (r : ℝ) (hr : r ∈ Icc 0 T) : ‖v r‖ ≤ √(2 * C / ρ) := by
    apply Real.le_sqrt_of_sq_le
    rw [le_div_iff₀ hρ]
    have hr' := he r hr
    unfold total at hr'
    linarith [m.nonneg r hr]
  rw [← Real.norm_eq_abs]
  exact (convex_Icc (0 : ℝ) T).norm_image_sub_le_of_norm_hasDerivWithin_le
    m.velocity hv hs ht

end Motion

variable {ι : Type*} {p : ι → H → ℝ} {x w y q : ι → ℝ → H}

/-- One energy constant for a family of models with a common upper bound
on initial energy. Neither gradient bounds nor a finite index set are needed. -/
theorem uniform_energy (hρ : 0 < ρ) (hb : ContinuousOn b (Icc 0 T))
    (hm : ∀ i, Motion ρ T b (p i) (x i) (w i) (y i) (q i))
    (h0 : ∀ i, total ρ (p i) (x i) (w i) 0 ≤ C) :
    ∃ M : ℝ, 0 < M ∧ ∀ i, ∀ t ∈ Icc 0 T, total ρ (p i) (x i) (w i) t ≤ M := by
  obtain ⟨B, hB⟩ := isCompact_Icc.exists_bound_of_continuousOn hb
  let D := (√(1 + 2 * C) + B / √ρ * T) ^ 2 / 2
  have hD : 0 ≤ D := by unfold D; positivity
  exact ⟨D + 1, by linarith, fun i t ht =>
    ((hm i).energy_bound hρ hB (h0 i) ht).trans (le_add_of_nonneg_right zero_le_one)⟩

theorem uniform_time (hρ : 0 < ρ)
    (hm : ∀ i, Motion ρ T b (p i) (x i) (w i) (y i) (q i))
    (he : ∀ i, ∀ t ∈ Icc 0 T, total ρ (p i) (x i) (w i) t ≤ C) :
    ∃ K : ℝ, 0 < K ∧ ∀ i, ∀ s ∈ Icc 0 T, ∀ t ∈ Icc 0 T,
      ‖x i t - x i s‖ ≤ K * |t - s| := by
  refine ⟨√(2 * C / ρ) + 1, by positivity, fun i s hs t ht => ?_⟩
  exact ((hm i).time_bound hρ (he i) hs ht).trans
    (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (abs_nonneg _))

end NonLocalLib.Kernel.Trajectory
