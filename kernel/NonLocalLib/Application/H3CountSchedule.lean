module

public import NonLocalLib.Application.H3SpatialPath
public import NonLocalLib.Application.H3RenewalScaling
public import NonLocalLib.Kernel.InverseContinuity
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-!
# H3 · Schedules of renewal counts

The normalized count is observed on real time. Multiple zero waits
are allowed. The paths of the walk may skip arbitrarily many indices
at one calendar time, but keep both one-sided limits.
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.H3.Jump

open MeasureTheory Set Filter Topology
open scoped RealInnerProductSpace ENNReal
open NonLocalLib.Kernel NonLocalLib.Application.H3Fifth
open ProbabilityTheory Spatial LimitWalk Stopping
open Skorokhod
open IndependentLimits Clock Payoff
open InverseClock Renewal

variable {Ω W E : Type*} [MeasurableSpace Ω] [MeasurableSpace W]
    {P : Measure Ω} {Q : Measure W} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
    [SecondCountableTopology E] {Y : ℕ → Ω → E} {B : ℝ → E ≃L[ℝ] E}
    {A : W → ℝ → E} {a δ ε η r T : ℝ} {k m n : ℕ} {F : E ≃L[ℝ] E}

variable {N : ℝ → ℕ} {u : ℕ → ℝ} {s t h : ℝ}

variable {K : ℝ → E →L[ℝ] E} [SecondCountableTopology (E →L[ℝ] E)]

variable {G H : Type*} [MeasurableSpace G] [MeasurableSpace H]
    {R : Measure G} {L : Measure H} [IsProbabilityMeasure R] [IsProbabilityMeasure L]
    {J : ℕ → G → ℝ} {U : H → ℝ → ℝ} {b : ℕ → ℝ} {q : ℝ → ℝ} {c β : ℝ}

def indices (J : ℕ → G → ℝ) (c : ℝ) (g : G) (t : ℝ) := renewals J g (c*t)

def counts (q : ℝ → ℝ) (J : ℕ → G → ℝ) (c : ℝ) (g : G) (t : ℝ) :=
  (indices J c g t:ℝ) / q c

def trials (B : ℝ → E ≃L[ℝ] E) (Y : ℕ → Ω → E) (q : ℝ → ℝ) (J : ℕ → G → ℝ)
    (c : ℝ) (p : Ω × G) := track Y (B (q c)) (indices J c p.2) p.1

def motion (A : W → ℝ → E) (U : H → ℝ → ℝ) (p : W × H) (t : ℝ) :=
  A p.1 (inverse (U p.2) t)

def passage (U : H → ℝ → ℝ) (w : H) := inverse (U w)

omit [MeasurableSpace G] in
theorem scheduled (J : ℕ → G → ℝ) (hc : 0 < c) (g : G) : Schedule (indices J c g) := by
  intro i
  refine ⟨totals (Renewal.version J) g i/c,fun t ht => ?_⟩
  rw [indices,renewal_iff J g _ (mul_nonneg hc.le ht),div_le_iff₀ hc,mul_comm t]

omit [MeasurableSpace Ω] [MeasurableSpace G] [MeasurableSpace E] [BorelSpace E]
    [SecondCountableTopology E] [SecondCountableTopology (E →L[ℝ] E)] in
theorem trials_regular (Y : ℕ → Ω → E) (B : ℝ → E ≃L[ℝ] E) (q : ℝ → ℝ)
    (J : ℕ → G → ℝ) (hc : 0 < c) (p : Ω × G) : IsCadlag (trials B Y q J c p) := by
  have hn (t : ℝ) (ht : t < 0) : indices J c p.2 t = 0 := by
    simp [indices,renewals,(mul_neg_of_pos_of_neg hc ht).not_ge]
  have hp := scheduled J hc p.2
  refine hp.regular ?_ hn (fun i => B (q c) (walk Y i p.1))
  intro s t hst
  rcases lt_or_ge s 0 with hs|hs
  · rw [hn s hs]
    exact Nat.zero_le _
  exact hp.mono hs hst

theorem index_measurable (hm : ∀ i, Measurable (J i)) (c t : ℝ) :
    Measurable (fun g => indices J c g t) := renewals_measurable hm _

theorem clock_observations (w : Attracted R L J b U) (d : Law L U β) (hf : Free L U)
    (hk : Tendsto (fun r => normal b (q r)*r) atTop (𝓝 1)) :
    Observations R (counts q J) atTop L (passage U) := by
  intro h hh n
  exact (renewal_scaling w d (hf Unit) (hf (Fin (n+1))) hk
    (fun i => tick h i.val) (fun _ => tick_nn hh _)).2.2

#print axioms trials_regular
#print axioms clock_observations

end NonLocalLib.Application.H3.Jump
