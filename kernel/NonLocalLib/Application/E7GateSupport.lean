module

public import NonLocalLib.Application.E7FifthFrontSupport
public import NonLocalLib.Application.E7GateLimit
public import NonLocalLib.Application.E7TailPointwise
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# E7 · Finite propagation and the radius of the support

Theorem 5.1 on p. 21. The barrier (5.1) vanishes outside the initial
ball. In (5.2) the positive part gives zero outside the advancing ball.
The solution class and the measurable representative are the same as
for the two decay estimates in Section 4.
-/

@[expose] public section
noncomputable section

namespace NonLocalLib.Application.E7Fifth.Viscous.FrontEnergy
open MeasureTheory Filter Topology Set Metric Module Real
open E12Energy
open scoped NNReal ENNReal RealInnerProductSpace

variable {a b c d k s r T t A B C L D M η δ μ α β q h w v n g Q P F ρ ε m B₀ l j R : ℝ}

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] [Nontrivial E]
    {x y z e : E} {u : E → ℝ} {U : ℝ → E → ℝ}

variable {Zw : ℝ → E → E} {S : Set E}

theorem at_every_time (h : EnergySolution s D L U) (hs : subcritical E s)
    (hD : 0 < D) (hL : 0 < L) (he : ‖e‖ ≤ ρ)
    (hC : Budget E s (transportFactor E s D) (divergenceFactor E s D)
      L (∫ x, U 0 x) ρ C)
    (h₀ : ∀ᵐ z ∂volume, U 0 z ≤ wall L A e z) (ht : 0 < T) :
    ∀ᵐ x ∂volume, U T x ≤ wall L (A+C*T) e x := by
  obtain ⟨Zw,hp⟩ := h.equation T ht
  have hM : 0 ≤ ∫ x, U 0 x :=
    integral_nonneg_of_ae ((h.slice 0 le_rfl).bounds.mono fun _ hh => hh.1)
  have hv := hp.motion hs hD hM le_rfl
  have hn : ∀ᵐ x : E, ∀ n : ℕ, x ∈ closedBall (0:E) n → U T x ≤ wall L (A+C*T) e x := by
    apply ae_all_iff.mpr
    intro n
    apply (ae_restrict_iff' measurableSet_closedBall).mp
    have hi := wall_window (S:=closedBall (0:E) n) Subset.rfl L (A+C*T) e
    refine ae_le_of_forall_setIntegral_le (h.space _ ht.le).integrableOn hi ?_
    intro S hm _
    rw [Measure.restrict_restrict hm]
    let D' := S ∩ closedBall (0:E) n
    have hd : D' ⊆ closedBall (0:E) n := inter_subset_right
    exact left_average ht (continuity_of_windows h.space h.trace D')
      (fun l hl hl' => front_window hv hl hl' hL hs hD he hC h₀ hd)
  filter_upwards [hn] with x hx
  obtain ⟨n,hn'⟩ := exists_nat_gt ‖x‖
  exact hx n (by rw [mem_closedBall,dist_zero_right]; exact hn'.le)

theorem at_every_point (h : EnergySolution s D L U) (hs : subcritical E s)
    (hD : 0 < D) (hL : 0 < L) (he : ‖e‖ ≤ ρ)
    (hC : Budget E s (transportFactor E s D) (divergenceFactor E s D)
      L (∫ x, U 0 x) ρ C)
    (h₀ : ∀ᵐ z ∂volume, U 0 z ≤ wall L A e z) (ht : 0 < T) (x : E) :
    resolved U T x ∈ Icc 0 L ∧ resolved U T x ≤ wall L (A+C*T) e x :=
  h.pointwise ht.le (by unfold wall quad ramp level; fun_prop)
    (at_every_time h hs hD hL he hC h₀ ht) x

#print axioms at_every_time
#print axioms at_every_point

end NonLocalLib.Application.E7Fifth.Viscous.FrontEnergy

namespace NonLocalLib.Application.E7Fifth.Viscous.FrontEnergy
open MeasureTheory Filter Topology Set Metric Module Real
open E12Energy
open scoped NNReal ENNReal RealInnerProductSpace

variable {a b c d k s r T t A B C L D M η δ μ α β q h w v n g Q P F ρ ε m B₀ l j R : ℝ}

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] [Nontrivial E]
    {x y z e : E} {u : E → ℝ} {U : ℝ → E → ℝ}

omit [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] [Nontrivial E] in
theorem plane_above (hL : 0 < L) (ha : 0 < a)
    (he : ‖e‖ ≤ √(a/L)) (b : ℝ) (x : E) :
    profile a b x ≤ wall L (√(a/L)*b) e x := by
  rw [← rescale_cap hL ha b x]
  apply quad_mono hL.le
  unfold level
  have hh := (neg_le_abs _).trans (plane_dir he x)
  linarith only [hh]

omit [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] [Nontrivial E] in
theorem plane_touch (hL : 0 < L) (ha : 0 < a)
    (he : ⟪e,x⟫ = -√(a/L)*‖x‖) (b C T : ℝ) :
    wall L (√(a/L)*b+C*T) e x = profile a (b+C/√(a/L)*T) x := by
  have hρ : 0 < √(a/L) := by positivity
  rw [← rescale_cap hL ha _ x,wall,level,he]
  have h : √(a/L)*b+C*T + -√(a/L)*‖x‖ =
      √(a/L)*((b+C/√(a/L)*T)-‖x‖) := by
    rw [mul_sub,mul_add,← mul_assoc,mul_div_cancel₀ _ hρ.ne']
    ring
  rw [h]
  rfl

theorem radial_front (h : EnergySolution s D L U) (hs : subcritical E s)
    (hD : 0 < D) (hL : 0 < L) (ha : 0 < a)
    (hC : Budget E s (transportFactor E s D) (divergenceFactor E s D)
      L (∫ x, U 0 x) (√(a/L)) C)
    (h₀ : ∀ᵐ z ∂volume, U 0 z ≤ profile a b z) (ht : 0 < T) (x : E) :
    resolved U T x ∈ Icc 0 L ∧ resolved U T x ≤ profile a (b+C/√(a/L)*T) x := by
  obtain ⟨e,he,hx⟩ := least_direction (show 0 < √(a/L) by positivity) x
  have hi : ∀ᵐ z ∂volume, U 0 z ≤ wall L (√(a/L)*b) e z :=
    h₀.mono fun z hz => hz.trans (plane_above hL ha he b z)
  rw [← plane_touch hL ha hx b C T]
  exact at_every_point h hs hD hL he hC hi ht x

theorem speed_exponent (hL : 0 < L) (ha : 0 < a) (C s : ℝ) :
    (√(a/L))^(2-2*s)*C*L/√(a/L) = advance C L a s := by
  have hρ : 0 < √(a/L) := by positivity
  rw [← rescale_speed hL ha,div_eq_iff hρ.ne',
    show (2:ℝ)-2*s=(1-2*s)+1 by ring,Real.rpow_add hρ,Real.rpow_one]
  ring

#print axioms plane_above
#print axioms plane_touch
#print axioms radial_front
#print axioms speed_exponent

end NonLocalLib.Application.E7Fifth.Viscous.FrontEnergy

namespace NonLocalLib.Application.E7Fifth.Viscous.FrontEnergy
open MeasureTheory Filter Topology Set Metric Module Real
open E12Energy
open scoped NNReal ENNReal RealInnerProductSpace

variable {a b c d k s r T t A B C L D M η δ μ α β q h w v n g Q P F ρ ε m B₀ l j R : ℝ}

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] [Nontrivial E]
    {x y z e : E} {u : E → ℝ} {U : ℝ → E → ℝ}

def speedConstant (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] (s D : ℝ) :=
  |lowConstant E s (transportFactor E s D) (divergenceFactor E s D)|+1

theorem small_orders (h : EnergySolution s D L U) (hs : subcritical E s) (hl : s < 1/2)
    (hD : 0 < D) (hL : 0 < L) (ha : 0 < a)
    (h₀ : ∀ᵐ z ∂volume, U 0 z ≤ profile a b z) (ht : 0 < T) (x : E) :
    resolved U T x ≤ profile a (b+advance (speedConstant E s D) L a s*T) x := by
  obtain ⟨hc,hk⟩ := factors_positive hs hD
  have hC := low_rate E ⟨hs.1.1,hl⟩ hc hk hL (∫ x, U 0 x)
    (show 0 < √(a/L) by positivity)
  rw [← speed_exponent hL ha]
  exact (radial_front h hs hD hL ha hC h₀ ht x).2

theorem all_orders (h : EnergySolution s D L U) (hs : subcritical E s)
    (hD : 0 < D) (hL : 0 < L) (ha : 0 < a) (h₀ : ∀ᵐ z ∂volume, U 0 z ≤ profile a b z) :
    ∃ C > (0:ℝ), ∀ t > 0, ∀ x, resolved U t x ≤ profile a (b+C*t) x := by
  obtain ⟨hc,hk⟩ := factors_positive hs hD
  have hρ : 0 < √(a/L) := by positivity
  have hC := high_rate E hs.1 hc hk hL (∫ x, U 0 x) hρ
  exact ⟨_,div_pos hC.pos hρ,fun t ht x => (radial_front h hs hD hL ha hC h₀ ht x).2⟩

omit [Nontrivial E] in
theorem bound_resolved (h : EnergySolution s D L U) (t : ℝ) (ht : 0 ≤ t) (x : E) :
    resolved U t x ∈ Icc 0 L :=
  (h.pointwise ht (f:=fun _ => L) continuous_const
    ((h.slice t ht).bounds.mono fun _ hx => hx.2) x).1

def CompactDatum (u : E → ℝ) : Prop :=
  ∃ R > (0:ℝ), ∀ᵐ x ∂volume, u x ≠ 0 → ‖x‖ ≤ R

omit [Nontrivial E] in
theorem compact_datum (hu : HasCompactSupport u) : CompactDatum u := by
  obtain ⟨R,hR,hR'⟩ := hu.isCompact.isBounded.exists_pos_norm_le
  exact ⟨R,hR,Eventually.of_forall fun x hx => hR' x
    (subset_tsupport _ (show x ∈ Function.support u from hx))⟩

theorem front_support (h : EnergySolution s D L U) (hs : subcritical E s)
    (hD : 0 < D) (hL : 0 < L) (h₀ : CompactDatum (U 0)) :
    ∃ b > (0:ℝ), ∃ C > (0:ℝ), ∀ t > 0, ∀ x, b+C*t ≤ ‖x‖ → resolved U t x = 0 := by
  obtain ⟨R,hR,hR'⟩ := h₀
  have hi : ∀ᵐ x ∂volume, U 0 x ≤ profile L (R+1) x := by
    filter_upwards [(h.slice 0 le_rfl).bounds,hR'] with x hx hh
    by_cases he : U 0 x = 0
    · rw [he]
      exact profile_nonneg hL _ _
    have hp := hh he
    have hz : 1 ≤ max (R+1-‖x‖) 0 := le_max_of_le_left (by linarith only [hp])
    exact hx.2.trans (le_mul_of_one_le_right hL.le (one_le_pow₀ hz))
  obtain ⟨C,hC,hf⟩ := all_orders h hs hD hL hL hi
  refine ⟨R+1,by positivity,C,hC,?_⟩
  intro t ht x hx
  have he := hf t ht x
  rw [profile,max_eq_right (sub_nonpos.mpr hx),zero_pow (by decide : 2 ≠ 0),mul_zero] at he
  exact le_antisymm he (bound_resolved h t ht.le x).1

#print axioms small_orders
#print axioms all_orders
#print axioms bound_resolved
#print axioms compact_datum
#print axioms front_support

end NonLocalLib.Application.E7Fifth.Viscous.FrontEnergy

namespace NonLocalLib.Application.E7Fifth.Viscous.FrontEnergy
open MeasureTheory Filter Topology Set Metric Module Real
open E12Energy
open scoped NNReal ENNReal RealInnerProductSpace

variable {a b c d k s r T t A B C L D M η δ μ α β q h w v n g Q P F ρ ε m B₀ l j R : ℝ}

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] [Nontrivial E]
    {x y z e : E} {u : E → ℝ} {U : ℝ → E → ℝ}

-- claim: E7-t5-1@1
/-- Caffarelli and Vázquez, arXiv:1001.0410v2, p. 21, (5.1)–(5.2).
The pressure has the fixed positive Riesz normalization D for this
dimension and order. The solution is given, as in the hypothesis of
Theorem 5.1. The same representative is used for every barrier. -/
theorem measured51 (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] [Nontrivial E]
    (hs : subcritical E s) (hD : 0 < D) :
    ∃ C₀ > (0:ℝ), ∀ L : ℝ, ∀ U : ℝ → E → ℝ, EnergySolution s D L U →
      CompactDatum (U 0) →
      EnergySolution s D L (resolved U) ∧
      (∀ t ≥ 0, resolved U t =ᵐ[volume] U t) ∧
      (∀ t ≥ 0, ∀ x, resolved U t x ∈ Icc 0 L) ∧
      (∃ b > (0:ℝ), ∃ C > (0:ℝ), ∀ t > 0, HasCompactSupport (resolved U t) ∧
        ∀ x, b+C*t ≤ ‖x‖ → resolved U t x = 0) ∧
      (s < 1/2 → ∀ a > 0, ∀ b > 0, (∀ᵐ x ∂volume, U 0 x ≤ profile a b x) →
        ∀ t > 0, ∀ x, resolved U t x ≤ profile a (b+advance C₀ L a s*t) x) ∧
      (1/2 ≤ s → ∀ a > 0, ∀ b > 0, (∀ᵐ x ∂volume, U 0 x ≤ profile a b x) →
        ∃ v : ℝ → ℝ, StrictMono v ∧ (∀ t ≥ 0, 0 < v t) ∧
          ∀ t > 0, ∀ x, resolved U t x ≤ profile a (b+v t*t) x) := by
  refine ⟨speedConstant E s D,by unfold speedConstant; positivity,?_⟩
  intro L U h hi
  refine ⟨h.canonical,h.same,bound_resolved h,?_⟩
  have hL : 0 ≤ L := (bound_resolved h 0 le_rfl 0).1.trans (bound_resolved h 0 le_rfl 0).2
  rcases hL.eq_or_lt with hz|hl
  · subst L
    have hz (t : ℝ) (ht : 0 < t) (x : E) : resolved U t x = 0 :=
      le_antisymm (bound_resolved h t ht.le x).2 (bound_resolved h t ht.le x).1
    refine ⟨⟨1,one_pos,1,one_pos,fun t ht => ⟨compact_at (r:=1+1*t)
      (fun x _ => hz t ht x),fun x _ => hz t ht x⟩⟩,?_,?_⟩
    · intro _ a ha _ _ _ t ht x
      rw [hz t ht]; exact profile_nonneg ha _ _
    intro _ a ha _ _ _
    refine ⟨fun t => t+1,strictMono_id.add_const _,fun _ ht => by positivity,?_⟩
    intro t ht x
    rw [hz t ht]; exact profile_nonneg ha _ _
  obtain ⟨b,hb,C,hC,hf⟩ := front_support h hs hD hl hi
  refine ⟨⟨b,hb,C,hC,fun t ht => ⟨compact_at (hf t ht),hf t ht⟩⟩,?_,?_⟩
  · intro hs' a ha _ _ h₀ _ ht x
    exact small_orders h hs hs' hD hl ha h₀ ht x
  intro _ a ha B _ h₀
  obtain ⟨v,hv,hg⟩ := all_orders h hs hD hl ha h₀
  refine ⟨fun t => t+v,strictMono_id.add_const _,fun _ ht => by positivity,?_⟩
  intro t ht x
  exact (hg t ht x).trans (profile_mono ha (by linarith only [sq_nonneg t]) _)

#print axioms measured51

end NonLocalLib.Application.E7Fifth.Viscous.FrontEnergy
