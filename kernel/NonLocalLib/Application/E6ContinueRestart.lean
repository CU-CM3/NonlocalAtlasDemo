module

public import NonLocalLib.Application.E6ContinueUnbounded
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# E6 · Positive-time regularity for arbitrary weak trajectories

Pick one finite-energy time before the requested starting time. The
restart inequality propagates finite pressure energy to all later
times, even if no L∞ or extra Lᵖ estimate is known. Apply the velocity
construction to differences from the starting midpoint power, which
are in L² regardless of whether that starting power itself is in L².
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.E6Continue
open MeasureTheory Filter Topology Real Set
open E6Mild E6MildTests E6StepMoment E5Tests
open NonLocalLib.Kernel ImplicitFlow ContractiveExtension
open scoped NNReal ENNReal RealInnerProductSpace


variable {X : Type*} [MeasurableSpace X] {μ : Measure X} {κ : Measure (X × X)}
    {m a t s : ℝ} {J : Resolver μ} {T : Flow (bounded μ)}
    {f : Lp ℝ 1 μ} {P : Energy κ}

variable {U : ℝ → Lp ℝ 1 μ} {L : ℝ}

theorem restart_regular [SigmaFinite μ] (hκ : κ ≪ μ.prod μ) (hm : 0 < m)
    (hT : BoundedFlow κ m J T) (hp : Power κ m (U a) P)
    (he : ∀ s ≥ a, ∀ t > s, T.evolve (t-s).toNNReal (U s) = U t)
    (hl : ∀ t ≥ a, ∀ s ≥ t, ‖U s-U t‖ ≤ L*(s-t)) :
    Regular μ a L U := by
  let G := fun t => selector κ m (U t)
  have hG (t : ℝ) (ht : a ≤ t) : Power κ m (U t) (G t) := by
    unfold G
    rcases ht.eq_or_lt with rfl | h'
    · rw [selector_eq hp]
      exact hp
    obtain ⟨Q,hQ,_⟩ := unbounded_cost hκ hm hT hp (Real.toNNReal_pos.mpr (sub_pos.mpr h'))
    rw [he a le_rfl _ h'] at hQ
    rw [selector_eq hQ]
    exact hQ
  let D := fun t => constant m * ‖G t‖^2
  have hc (s : ℝ) (hs : a ≤ s) (t : ℝ) (ht : s < t) :
      Integrable (cost m (U t) (U s)) μ ∧
      distance μ m (U t) (U s) ≤ (t-s)*(D s-D t) := by
    obtain ⟨Q,hQ,_,hi,hd⟩ := unbounded_cost hκ hm hT (hG s hs)
      (Real.toNNReal_pos.mpr (sub_pos.mpr ht))
    rw [he s hs t ht] at hQ hi hd
    refine ⟨hi,?_⟩
    rw [Real.coe_toNNReal _ (sub_nonneg.mpr ht.le),
      unique_jump hQ (hG t (hs.trans ht.le))] at hd
    unfold D
    rw [← mul_sub,← mul_assoc]
    exact hd
  let Z := fun t x => zed m (U t) x-zed m (U a) x
  have control : Control μ a Z D := by
    refine ⟨fun _ _ => mul_nonneg (constant_pos m).le (sq_nonneg _),
      fun _ _ => (zed_meas hm _).sub (zed_meas hm _),?_,?_⟩
    · intro t ht
      rcases ht.eq_or_lt with rfl | h'
      · simp [Z]
      exact (hc a le_rfl t h').1
    intro s hs t ht
    simp only [Z,sub_sub_sub_cancel_right]
    exact (hc s hs t ht).2
  obtain ⟨V,_,hV⟩ := power_velocity control
  let W := zed m (U a)
  have hmid := midpoint_pos hm
  have hv := (Lp.stronglyMeasurable V).measurable
  have h : Change μ a (midpoint m)⁻¹ (primitive a W V) V U := by
    refine ⟨inv_pos.mpr hmid,primitive_meas (zed_meas hm _) hv a,hv,?_,
      fun b _ => primitive_ac V W a b⟩
    intro t ht
    filter_upwards [hV t ht] with x hx
    simp only [primitive,W,intervalIntegral.integral_of_le ht,hx,Z,sub_self,sub_zero,add_sub_cancel]
    exact recover_eq hmid _
  exact h.regular hl

open Module

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] [Nontrivial E]
    {ν : Measure E} [ν.IsAddHaarMeasure] {σ c : ℝ}
    {R : Resolver ν} {V : Flow (bounded ν)} {W : ℝ → Lp ℝ 1 ν}
    {G : ℝ → Energy (jumps ν σ c)}

theorem Entropy.Input.regular (h : Entropy.Input ν (jumps ν σ c) m W G)
    (hσ : σ ∈ Ioo (0:ℝ) 2) (hc : 0 < c) (hm : 0 < m) (ha : 0 < a) :
    ∃ L, Regular ν a L W := by
  obtain ⟨R,V,hV⟩ := E6EulerFlow.fractional ν hσ hc hm
  have hid {t : ℝ} (ht : 0 < t) : W t = V.evolve t.toNNReal (W 0) :=
    h.identify hσ hc hm hV ht
  have compose (s t : ℝ) (hs : 0 < s) (ht : s < t) :
      V.evolve (t-s).toNNReal (W s) = W t := by
    rw [hid hs,hid (hs.trans ht)]
    exact E6Continue.shift _ _ hs.le ht.le
  have hex : ∃ s ∈ Ioo (0:ℝ) a, Power (jumps ν σ c) m (W s) (G s) := by
    by_contra h'
    have hz : volume (Ioo (0:ℝ) a) = 0 :=
      measure_mono_null (t := {t | ¬(0 < t → Power (jumps ν σ c) m (W t) (G t))})
        (fun ⦃x⦄ hx h₀ => h' ⟨x,hx,h₀ hx.1⟩) (ae_iff.mp h.power)
    rw [Real.volume_Ioo,sub_zero] at hz
    exact (ENNReal.ofReal_pos.mpr ha).ne' hz
  obtain ⟨s,hs,hp⟩ := hex
  have hκ : jumps ν σ c ≪ ν.prod ν := withDensity_absolutelyContinuous _ _
  obtain ⟨P,hP,_⟩ := unbounded_cost hκ hm hV hp (Real.toNNReal_pos.mpr (sub_pos.mpr hs.2))
  rw [compose _ _ hs.1 hs.2] at hP
  have hl : ∃ L, ∀ t ≥ a, ∀ r ≥ t, ‖W r-W t‖ ≤ L*(r-t) := by
    by_cases hn : m = 1
    · subst m
      obtain ⟨δ,hδ,hδ'⟩ := Linear.small_increment hσ hc hV
      refine ⟨2*‖W 0‖/(δ*a),?_⟩
      intro t ht r hr
      rw [hid (ha.trans_le (ht.trans hr)),hid (ha.trans_le ht)]
      exact Linear.lipschitz hV hδ hδ' ha (W 0) ht hr
    refine ⟨2*‖W 0‖/(|m-1| * a),?_⟩
    intro t ht r hr
    rw [hid (ha.trans_le (ht.trans hr)),hid (ha.trans_le ht)]
    exact travel (law hV hm hn _) hn ((V.time hV.time _).comp continuous_real_toNNReal) ha ht hr
  obtain ⟨L,hL⟩ := hl
  exact ⟨L,restart_regular hκ hm hV hP (fun s hs t ht => compose s t (ha.trans_le hs) ht) hL⟩

#print axioms Entropy.Input.regular

end NonLocalLib.Application.E6Continue
