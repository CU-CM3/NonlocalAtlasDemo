module

public import NonLocalLib.Application.H3FifthIncrement
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Summing the increment bound

A change-of-variance inequality on deterministic subintervals forces
zero variance at each fixed endpoint. Bounded convergence is used only
after obtaining a pathwise bound independent of the number of intervals.
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.H3.Dependence
open MeasureTheory ProbabilityTheory Filter Set Topology Real
open NonLocalLib.Kernel InverseClock

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

variable {Z : ℝ → Ω → ℝ} {T : ℝ}

def cost (Z : ℝ → Ω → ℝ) (T : ℝ) (n : ℕ) (ω : Ω) :=
  energy T n (fun t => Z t ω)

structure Curves (Z : ℝ → Ω → ℝ) : Prop where
  unit : ∀ t, UnitVal (Z t)
  start : ∀ ω, Z 0 ω = 1
  mono : ∀ ω, Antitone (fun t => Z t ω)
  cont : ∀ ω, Continuous (fun t => Z t ω)

theorem Curves.limit (g : Curves Z) (h : 0 ≤ T) (P : Measure Ω) [IsProbabilityMeasure P] :
    Tendsto (fun n => ∫ ω, cost Z T n ω ∂P) atTop (𝓝 0) := by
  have lim := tendsto_integral_of_dominated_convergence
    (F := cost Z T) (f := fun _ => (0:ℝ)) (μ := P) (fun _ => (1:ℝ))
    (fun n => by
      have hm : Measurable (cost Z T n) :=
        Finset.measurable_fun_sum (Finset.range (n+1)) fun i _ =>
          (((g.unit (point T n i)).meas.sub (g.unit (point T n (i+1))).meas).pow_const (2:ℕ))
      exact hm.aestronglyMeasurable) (integrable_const _)
    (fun n => Eventually.of_forall fun ω => by
      change ‖energy T n (fun t => Z t ω)‖ ≤ 1
      rw [Real.norm_eq_abs,abs_of_nonneg (energy_nn _ _ _)]
      exact energy_one h (g.mono ω) (fun t => (g.unit t).bound ω) n)
    (Eventually.of_forall fun ω =>
      energy_zero h (g.mono ω) (fun t => (g.unit t).bound ω) (g.cont ω))
  simpa using lim

theorem Curves.constant (g : Curves Z) (h : 0 < T)
    (bound : ∀ s t : ℝ, 0 < s → s < t →
      spread P (Z t) - spread P (Z s) ≤ ∫ ω, (Z s ω - Z t ω)^2 ∂P) :
    ∀ᵐ ω ∂P, Z T ω = ∫ v, Z T v ∂P := by
  have hz : spread P (Z 0) = 0 := by simp [spread,g.start]
  apply (g.unit T).rigid
  apply ge_of_tendsto' (g.limit h.le P)
  intro n
  let a := point T n
  have int : ∀ i ∈ Finset.range (n+1),
      Integrable (fun ω => (Z (a i) ω - Z (a (i+1)) ω)^2) P := by
    intro i _
    exact ((g.unit _).dec (g.unit _) fun ω =>
      g.mono ω (increasing h.le n (Nat.le_succ _))).power.int P
  unfold cost energy
  rw [integral_finsetSum _ int]
  calc
    _ = spread P (Z (a (n+1))) - spread P (Z (a 0)) := by
      rw [show a (n+1) = T from right T n, show a 0 = 0 from left T n,hz,sub_zero]
    _ = ∑ i ∈ Finset.range (n+1),
          (spread P (Z (a (i+1))) - spread P (Z (a i))) :=
      (Finset.sum_range_sub (fun i => spread P (Z (a i))) _).symm
    _ ≤ _ := by
      apply Finset.sum_le_sum
      intro i _
      have h₀ : 0 ≤ a i := (left T n).ge.trans (increasing h.le n (Nat.zero_le _))
      have hi : a i < a (i+1) := sub_pos.mp (by
        dsimp [a]
        rw [step]
        positivity)
      rcases h₀.eq_or_lt with hi₀ | hi₀
      · rw [← hi₀]
        let D := fun ω => 1 - Z (a (i+1)) ω
        have hd : UnitVal D := by
          have he : D = fun ω => Z 0 ω - Z (a (i+1)) ω := by simp [D,g.start]
          rw [he]
          exact (g.unit _).dec (g.unit _) fun ω => g.mono ω (hi₀ ▸ hi.le)
        have he : IndepFun (Z 0) D P := by
          rw [show Z 0 = fun _ => 1 from funext g.start]
          exact indepFun_const_left (1:ℝ) D
        exact change_bound (g.unit _) (g.unit _) hd he fun ω => by simp [D,g.start]
      · exact bound _ _ hi₀ hi

#print axioms Curves.constant

end NonLocalLib.Application.H3.Dependence
