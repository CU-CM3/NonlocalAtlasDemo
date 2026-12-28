module

public import NonLocalLib.Application.H3SpatialLaw
public import NonLocalLib.Kernel.OrderedComposition
public import NonLocalLib.Kernel.ClosedPathMeasurable
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-!
# H3 · The functional spatial limit

The original integer-indexed walk is viewed on the entire positive
half-line. The mesh need not avoid jumps of the limit at deterministic
times, because every split is matched by an order-preserving time change.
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

variable {Ω W E : Type*} [MeasurableSpace Ω] [MeasurableSpace W]
    {P : Measure Ω} {Q : Measure W} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
    [SecondCountableTopology E] {Y : ℕ → Ω → E} {B : ℝ → E ≃L[ℝ] E}
    {A : W → ℝ → E} {a δ ε η r T : ℝ} {k m n : ℕ} {F : E ≃L[ℝ] E}

variable {N : ℝ → ℕ} {u : ℕ → ℝ} {s t h : ℝ}

variable {K : ℝ → E →L[ℝ] E} [SecondCountableTopology (E →L[ℝ] E)]

def Free (Q : Measure W) (A : W → ℝ → E) :=
  ∀ (I : Type) [Fintype I], Separated I Q A

theorem Attraction.observations (p : Attraction P Q Y B K A) (hi : Free Q A)
    (hu : Tendsto u atTop atTop) :
    Observations P (fun n => scaled B Y (u n)) atTop Q A := by
  intro h hh n
  let d := fun i : Fin (n+1) => tick h i.val
  have eq : (fun w => LimitWalk.vector (nonnegative A) w d) = Skorokhod.sample h n ∘ A := by
    funext w i
    change A w (max (tick h i.val) 0) = _
    rw [max_eq_left (tick_nn hh _)]
    rfl
  have hh' := follow (p.marginals (hi (Fin (n+1))) d) hu
  rw [eq] at hh'
  exact hh'

omit [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E] [NormedSpace ℝ E] in
theorem Schedule.regular (p : Schedule N) (hm : Monotone N)
    (h : ∀ t < 0, N t = 0) (f : ℕ → E) :
    IsCadlag (fun t => f (N t)) := by
  refine counted hm ?_ f
  intro t
  rcases lt_or_ge t 0 with ht|ht
  · exact ⟨0,ht,fun v hv => (h v hv.2).trans (h t ht).symm⟩
  obtain ⟨b,hb⟩ := p (N t + 1)
  have hh : t < b := lt_of_not_ge fun he =>
    (Nat.not_succ_le_self _) ((hb t ht).mpr he)
  refine ⟨b,hh,fun v hv => le_antisymm ?_ (hm hv.1.le)⟩
  exact not_lt.mp fun he => hv.2.not_ge ((hb v (ht.trans hv.1.le)).mp he)

omit [MeasurableSpace Ω] [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    [SecondCountableTopology (E →L[ℝ] E)] in
theorem regular_spatial (hr : 0 < r) (B : ℝ → E ≃L[ℝ] E) (Y : ℕ → Ω → E) (ω : Ω) :
    IsCadlag (scaled B Y r ω) := by
  refine (counting_schedule hr).regular ?_ ?_ (fun i => B r (walk Y i ω))
  · exact fun _ _ he => Nat.floor_mono (mul_le_mul_of_nonneg_left
      (max_le_max he le_rfl) hr.le)
  intro t ht
  simp [counting,max_eq_right ht.le]

-- claim: H3-t4-1@1
/-- Theorem 4.1. The normalized walk converges to the operator motion
in local J1 in distribution, starting from the one-time input (2.8). -/
theorem spatial_j1 (p : Attraction P Q Y B K A) (hi : Free Q A) :
    (∀ n : ℕ, 0 < n → ∀ ω, IsCadlag (scaled B Y n ω)) ∧
    (∀ C, ClosedJ C → MeasurableSet (A ⁻¹' C) ∧
      ∀ n : ℕ, 0 < n → MeasurableSet (scaled B Y n ⁻¹' C)) ∧
    Weak ClosedJ P (fun n : ℕ => scaled B Y n) atTop Q A := by
  refine ⟨fun _ hn => regular_spatial (Nat.cast_pos.mpr hn) B Y,?_,?_⟩
  · intro C hc
    refine ⟨measurable_closed p.paths p.eval hc,?_⟩
    intro n hn
    refine measurable_closed (regular_spatial (Nat.cast_pos.mpr hn) B Y) ?_ hc
    intro t
    have hm := p.meas
    unfold scaled walk
    fun_prop
  exact functional (Eventually.of_forall p.paths) (p.observations hi tendsto_natCast_atTop_atTop)
    (spatial_resolved p.toSample (p.marginals (hi Unit)) p.paths p.eval tendsto_natCast_atTop_atTop)

#print axioms spatial_j1

end NonLocalLib.Application.H3.Jump
