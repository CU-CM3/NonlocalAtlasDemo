module

public import NonLocalLib.Application.E6ContinueCost
public import NonLocalLib.Application.E6ContinueSmooth
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# E6 · Energy and action on the entire positive-time tail

Restart the autonomous flow at half the waiting time. The action bound
compares any two later slices, including for originally unbounded data.
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.E6Continue
open MeasureTheory Filter Topology Real Set
open E6Mild E6MildTests E6StepMoment E5Tests
open NonLocalLib.Kernel ImplicitFlow ContractiveExtension
open scoped NNReal ENNReal RealInnerProductSpace

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} {κ : Measure (X × X)}
    {m a h k t : ℝ} {J : Resolver μ} {T : Flow (bounded μ)}

/-- Every positive-time slice has a bounded representative and finite
jump energy. The difference estimate retains the *drop* in energy,
which can be summed over arbitrarily many intervals. -/
structure Strip (μ : Measure X) (κ : Measure (X × X)) (m τ : ℝ)
    (U : ℝ → Lp ℝ 1 μ) (G : ℝ → Energy κ) (B : ℝ) : Prop where
  positive : 0 < B
  cap : ∀ s ≥ τ, Cap μ (U s) B
  lift : ∀ s ≥ τ, Power κ m (U s) (G s)
  monotone : ∀ s ≥ τ, ∀ t > s, ‖G t‖^2 ≤ ‖G s‖^2
  change : ∀ s ≥ τ, ∀ t > s, distance μ m (U t) (U s) ≤
    (t-s)*constant m*(‖G s‖^2 - ‖G t‖^2)

theorem later_cap (hm : 0 < m) (hT : BoundedFlow κ m J T) (f : bounded μ)
    {B : ℝ} (hB : 0 ≤ B) (hf : Cap μ f.val B) (t : ℝ≥0) :
    Cap μ (T.run t f).val B := by
  rcases (show 0 ≤ t from bot_le).eq_or_lt with h|h
  · rw [← h,T.start]
    exact hf
  apply E6StepIteration.closed (hT.limit f t h)
  exact Eventually.of_forall fun n => E6EulerConvergence.cap hm hT.equation
    (E6EulerGrid.width_pos h n) f hB hf (n+1)

theorem shift (T : Flow (bounded μ)) (f : Lp ℝ 1 μ) {s r : ℝ}
    (hs : 0 ≤ s) (hr : s ≤ r) :
    T.evolve (r-s).toNNReal (T.evolve s.toNNReal f) = T.evolve r.toNNReal f := by
  rw [← T.add]
  congr 2
  apply NNReal.eq
  rw [NNReal.coe_add,Real.coe_toNNReal _ (sub_nonneg.mpr hr),Real.coe_toNNReal _ hs,
    Real.coe_toNNReal _ (hs.trans hr),sub_add_cancel]

theorem strip (hκ : κ ≪ μ.prod μ) (hm : 0 < m) (hT : BoundedFlow κ m J T)
    (f : Lp ℝ 1 μ) {τ : ℝ} (hτ : 0 < τ)
    (hf : T.evolve (τ/2).toNNReal f ∈ bounded μ) :
    ∃ G B, Strip μ κ m τ (fun s => T.evolve s.toNNReal f) G B := by
  let U := fun s : ℝ => T.evolve s.toNNReal f
  let u : bounded μ := ⟨_,hf⟩
  obtain ⟨B,hB,hb⟩ := E6StepMoment.bound u
  have he (s : ℝ) (hs : τ ≤ s) : (T.run (s-τ/2).toNNReal u).val = U s := by
    rw [← T.agree]
    exact shift _ _ (half_pos hτ).le ((half_lt_self hτ).le.trans hs)
  have hi (s : ℝ) : ∃ G, τ ≤ s → Power κ m (U s) G := by
    by_cases hs : τ ≤ s
    · obtain ⟨G,hg,_⟩ := instant_energy hκ hm hT u
        (Real.toNNReal_pos.mpr (sub_pos.mpr ((half_lt_self hτ).trans_le hs)))
      exact ⟨G,fun _ => (he s hs) ▸ hg⟩
    exact ⟨0,fun h => (hs h).elim⟩
  choose G hG using hi
  have result (s : ℝ) (hs : τ ≤ s) (r : ℝ) (hr : s < r) :
      ‖G r‖^2 ≤ ‖G s‖^2 ∧ distance μ m (U r) (U s) ≤
        (r-s)*constant m*(‖G s‖^2 - ‖G r‖^2) := by
    let v := T.run (s-τ/2).toNNReal u
    have hv : v.val = U s := he s hs
    have hv' : Power κ m v.val (G s) := hv.symm ▸ hG s hs
    obtain ⟨P,hP,h₁,h₂⟩ := evolution_cost hκ hm hT v hv' (Real.toNNReal_pos.mpr (sub_pos.mpr hr))
    have he' : (T.run (r-s).toNNReal v).val = U r := by
      rw [← T.agree,hv]
      exact shift _ _ (hτ.le.trans hs) hr.le
    rw [he'] at hP
    rw [he',hv,Real.coe_toNNReal _ (sub_nonneg.mpr hr.le)] at h₂
    have eq := unique_jump hP (hG r (hs.trans hr.le))
    exact eq ▸ (show ‖P‖^2 ≤ ‖G s‖^2 ∧ distance μ m (U r) (U s) ≤
      (r-s)*constant m*(‖G s‖^2-‖P‖^2) from ⟨h₁,h₂⟩)
  refine ⟨G,B,hB,?_,hG,fun s hs r hr => (result s hs r hr).1,
    fun s hs r hr => (result s hs r hr).2⟩
  intro s hs
  change Cap μ (U s) B
  rw [← he s hs]
  exact later_cap hm hT u hB.le hb _

open Module

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] [Nontrivial E]
    {ν : Measure E} [ν.IsAddHaarMeasure] {σ c p : ℝ}
    {R : Resolver ν} {V : Flow (bounded ν)}

theorem fractional_strip (hσ : σ ∈ Ioo (0:ℝ) 2) (hm : 0 < m) (hc : 0 < c)
    (hV : BoundedFlow (jumps ν σ c) m R V)
    {f : Lp ℝ 1 ν} (hf : Admissible ν m σ f) {τ : ℝ} (hτ : 0 < τ) :
    ∃ G B, Strip ν (jumps ν σ c) m τ (fun s => V.evolve s.toNNReal f) G B := by
  obtain ⟨v,hv,_⟩ := restart hσ hm hc hV hf (Real.toNNReal_pos.mpr (half_pos hτ))
  exact strip (withDensity_absolutelyContinuous _ _) hm hV f hτ (hv ▸ v.property)

#print axioms fractional_strip

end NonLocalLib.Application.E6Continue
