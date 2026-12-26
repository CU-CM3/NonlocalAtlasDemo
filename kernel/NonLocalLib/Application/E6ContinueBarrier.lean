module

public import NonLocalLib.Application.E6ContinueComparison
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# E6 · A continuous-time barrier for the resolvent grid

For the i-th grid iterate the quadratic barrier has derivative exactly
equal to the backward difference of consecutive barriers divided by
the time step. The extra i r² term disappears in the Euler limit.
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.E6Continue
open MeasureTheory Filter Topology Real Set
open E6Mild E6MildTests E6StepMoment E5Tests
open NonLocalLib.Kernel ImplicitFlow ContractiveExtension
open scoped NNReal ENNReal RealInnerProductSpace


namespace Entropy

variable {r T ε A : ℝ} {D B F L : ℝ → ℝ}

theorem overcome (hr : 0 < r) (hT : 0 ≤ T) (hD : Continuous D) (hB : Continuous B)
    (hF : Continuous F) (hL : Continuous L)
    (h₀ : D 0 ≤ F 0) (hB₀ : ∀ s ∈ Icc 0 T, B s ≤ L s)
    (hd : ∀ t, HasDerivAt F ((L t-F t)/r) t)
    (hi : ∀ a b : ℝ, 0 < a → a ≤ b →
      D b-D a ≤ ∫ t in Ioc a b, (B t-D t)/r) :
    ∀ t ∈ Icc 0 T, D t ≤ F t := by
  obtain ⟨t,ht,hm⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr hT)
    (hD.sub hF).continuousOn
  intro x hx
  have hx' : D x-F x ≤ D t-F t := hm hx
  by_contra! h
  have hp : F t < D t := by linarith only [hx',h]
  have ht₀ : 0 < t := ht.1.lt_of_ne fun h => by subst t; exact hp.not_ge h₀
  have he : ∀ᶠ y in 𝓝 t, 0 < y ∧ F y < D y :=
    (lt_mem_nhds ht₀).and (hF.continuousAt.eventually_lt hD.continuousAt hp)
  obtain ⟨η,hη,he'⟩ := Metric.eventually_nhds_iff.mp he
  let a := t-η/2
  have ha : a < t := by unfold a; linarith only [hη]
  have ha' (s : ℝ) (hs : s ∈ Icc a t) : 0 < s ∧ F s < D s := by
    apply he'
    rw [Real.dist_eq,abs_of_nonpos (sub_nonpos.mpr hs.2)]
    have h₁ : t-η/2 ≤ s := hs.1
    linarith only [h₁,hη]
  have ha₀ := (ha' a (left_mem_Icc.mpr ha.le)).1
  have hh (s : ℝ) (hs : s ∈ Icc a t) : (B s-D s)/r < (L s-F s)/r := by
    apply div_lt_div_of_pos_right _ hr
    linarith only [hB₀ s ⟨ha₀.le.trans hs.1,hs.2.trans ht.2⟩,(ha' s hs).2]
  have hg : Continuous (fun t => (L t-F t)/r) := (hL.sub hF).div_const _
  have h₁ := intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt
    ha ((hB.sub hD).div_const r).continuousOn hg.continuousOn
    (fun s hs => (hh s ⟨hs.1.le,hs.2⟩).le)
    ⟨t,right_mem_Icc.mpr ha.le,hh t (right_mem_Icc.mpr ha.le)⟩
  have h₂ := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ha.le hF.continuousOn
    (fun t _ => hd t) (hg.intervalIntegrable _ _)
  rw [h₂,intervalIntegral.integral_of_le ha.le] at h₁
  simp only [Pi.sub_apply] at h₁
  have h₃ : D a-F a ≤ D t-F t := hm ⟨ha₀.le,ha.le.trans ht.2⟩
  linarith only [hi a t ha₀ ha.le,h₁,h₃]

def barrier (ε A r : ℝ) (i : ℕ) (t : ℝ) := ε + A*((t-i*r)^2 + i*r^2)

theorem barrier_deriv (hr : 0 < r) (ε A : ℝ) (i : ℕ) (t : ℝ) :
    HasDerivAt (barrier ε A r (i+1))
      ((barrier ε A r i t - barrier ε A r (i+1) t)/r) t := by
  have h := (((((hasDerivAt_id' t).sub_const (((i+1:ℕ):ℝ)*r)).pow 2).add_const
    (((i+1:ℕ):ℝ)*r^2)).const_mul A).const_add ε
  unfold barrier
  convert h using 1
  simp only [Nat.cast_succ]
  field_simp
  ring

theorem barrier_continuous (ε A r : ℝ) (i : ℕ) : Continuous (barrier ε A r i) := by
  unfold barrier
  fun_prop

theorem compare_grid (hr : 0 < r) (hT : 0 ≤ T) (D : ℕ → ℝ → ℝ)
    (hD : ∀ i, Continuous (D i))
    (h₀ : ∀ s ∈ Icc 0 T, D 0 s ≤ barrier ε A r 0 s)
    (hi : ∀ i, D i 0 ≤ barrier ε A r i 0)
    (hd : ∀ i, ∀ a b : ℝ, 0 < a → a ≤ b →
      D (i+1) b-D (i+1) a ≤ ∫ t in Ioc a b, (D i t-D (i+1) t)/r) :
    ∀ i, ∀ t ∈ Icc 0 T, D i t ≤ barrier ε A r i t := by
  intro i
  induction i with
  | zero => exact h₀
  | succ i ih =>
    exact overcome hr hT (hD _) (hD _) (barrier_continuous _ _ _ _) (barrier_continuous _ _ _ _)
      (hi _) ih (barrier_deriv hr ε A i) (hd i)

#print axioms compare_grid

end Entropy

end NonLocalLib.Application.E6Continue
