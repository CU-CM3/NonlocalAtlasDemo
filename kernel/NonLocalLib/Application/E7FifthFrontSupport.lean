module

public import NonLocalLib.Application.E7FifthFrontScaling
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# E7 · Finite propagation for regularization-limit solutions

Caffarelli and Vázquez, arXiv:1001.0410v2 (2010), pp. 10–25.
Theorem 5.1, pp. 21–25. The positive-part square encodes the
specified cutoff outside the advancing ball. We use 0 < s < 1
from (3.1), as in the statement before the larger-order sentence.
The approximation class is the same as for the exponential results.
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.E7Fifth
open MeasureTheory Filter Topology Set Metric Module Real
open E12Energy
open scoped NNReal ENNReal RealInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] [Nontrivial E]
    {a b c d k s r T t A B C L D M η δ μ α β : ℝ}
    {x y z e : E} {u : E → ℝ} {U : ℝ → E → ℝ}

variable {R l : ℝ} {S : Set E} {W : ℝ → E → ℝ}

variable {v g p q h w H ρ σ ℓ m : ℝ} {G : E → ℝ}

omit [Nontrivial E] in
theorem precise_nonneg (hn : ∀ x, 0 ≤ u x) (x : E) : 0 ≤ precise u x := by
  unfold precise
  split
  · exact hn _
  exact le_rfl

omit [Nontrivial E] in
theorem precise_zero (h : ∀ x, u x ∈ Icc (0:ℝ) 0) (x : E) : precise u x = 0 := by
  unfold precise
  split
  · exact le_antisymm (h x).2 (h x).1
  rfl

theorem bounded_front (hs : s ∈ Ioo (0:ℝ) 1) (hc : 0 < c) (hk : 0 < k)
    (hL : 0 < L) (hU : FromRegularized s c k L U)
    (hb : ∀ t ≥ 0, ∀ x, U t x ∈ Icc (0:ℝ) L) (h₀ : HasCompactSupport (U 0)) :
    ∃ b > (0:ℝ), ∃ C > (0:ℝ), ∀ t > 0, ∀ x, b+C*t ≤ ‖x‖ → precise (U t) x = 0 := by
  obtain ⟨R,hR,hR'⟩ := h₀.isCompact.isBounded.exists_pos_norm_le
  have hi (x : E) : U 0 x ≤ profile L (R+1) x := by
    by_cases hx : U 0 x = 0
    · rw [hx]
      exact profile_nonneg hL _ _
    have hp := hR' x (subset_tsupport _ (show x ∈ Function.support (U 0) from hx))
    have hz : 1 ≤ max (R+1-‖x‖) 0 := le_max_of_le_left (by linarith only [hp])
    exact (hb 0 le_rfl x).2.trans (le_mul_of_one_le_right hL.le (one_le_pow₀ hz))
  obtain ⟨C,hC,h⟩ := all_front (E:=E) hs hc hk hL hL (R+1)
  refine ⟨R+1,by positivity,C,hC,?_⟩
  intro t ht x hx
  have he := h U hU hi _ ht x
  rw [profile,max_eq_right (sub_nonpos.mpr hx),zero_pow (by decide : 2 ≠ 0),mul_zero] at he
  exact le_antisymm he (precise_nonneg (fun y => (hb _ ht.le y).1) x)

omit [MeasurableSpace E] [BorelSpace E] [Nontrivial E] in
theorem compact_at {f : E → ℝ} {r : ℝ} (h : ∀ x, r ≤ ‖x‖ → f x = 0) :
    HasCompactSupport f := by
  let := FiniteDimensional.proper ℝ E
  apply HasCompactSupport.intro (isCompact_closedBall (0:E) r)
  intro x hx
  exact h _ (show r < ‖x‖ by simpa [mem_closedBall] using hx).le

-- claim: E7-t5-1@1
/-- Theorem 5.1, (5.1)–(5.2). The constant is fixed before the height,
the solution, the curvature and the initial radius are specified.
The larger-order statement uses a strictly increasing speed. The
estimate for the support is uniform on each bounded time interval.
The Riesz parameter range is 0<s<1 (s<1/2 in dimension one). -/
theorem theorem51 (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] [Nontrivial E]
    (hs : s ∈ Ioo (0:ℝ) 1) (hc : 0 < c) (hk : 0 < k) :
    ∃ C₀ > (0:ℝ), ∀ L : ℝ, ∀ U : ℝ → E → ℝ, FromRegularized s c k L U →
      (∀ t ≥ 0, ∀ x, U t x ∈ Icc (0:ℝ) L) → HasCompactSupport (U 0) →
      (∃ b > (0:ℝ), ∃ C > (0:ℝ), ∀ t > 0,
        precise (U t) =ᵐ[volume] U t ∧ HasCompactSupport (precise (U t)) ∧
        ∀ x, b+C*t ≤ ‖x‖ → precise (U t) x = 0) ∧
      (s < 1/2 → ∀ a > 0, ∀ b > 0, (∀ x, U 0 x ≤ profile a b x) →
        ∀ t > 0, ∀ x, precise (U t) x ≤ profile a (b+advance C₀ L a s*t) x) ∧
      (1/2 ≤ s → ∀ a > 0, ∀ b > 0, (∀ x, U 0 x ≤ profile a b x) →
        ∃ D : ℝ → ℝ, StrictMono D ∧ (∀ t ≥ 0, 0 < D t) ∧
        ∀ t > 0, ∀ x, precise (U t) x ≤ profile a (b+D t*t) x) := by
  refine ⟨frontConstant E s c k,by unfold frontConstant; positivity,?_⟩
  intro L U hU hb h₀
  have hL : 0 ≤ L := (hb 0 le_rfl 0).1.trans (hb 0 le_rfl 0).2
  rcases hL.eq_or_lt with hz|hl
  · subst L
    have hzero (t : ℝ) (ht : 0 < t) (x : E) : precise (U t) x = 0 :=
      precise_zero (hb _ ht.le) _
    refine ⟨⟨1,one_pos,1,one_pos,fun t ht => ⟨precise_ae _,
      compact_at (r:=1+1*t) (fun x _ => hzero t ht x),fun x _ => hzero t ht x⟩⟩,?_,?_⟩
    · intro _ a ha _ _ _ t ht x
      rw [hzero t ht]
      exact profile_nonneg ha _ _
    intro _ a ha _ _ _
    refine ⟨fun t => t+1,strictMono_id.add_const _,fun _ ht => by positivity,?_⟩
    intro t ht x
    rw [hzero t ht]
    exact profile_nonneg ha _ _
  obtain ⟨b,hb',C,hC,h⟩ := bounded_front hs hc hk hl hU hb h₀
  refine ⟨⟨b,hb',C,hC,fun t ht => ⟨precise_ae _,compact_at (h t ht),h t ht⟩⟩,?_,?_⟩
  · intro hs' a ha _ _ hi _ ht x
    exact small_front ⟨hs.1,hs'⟩ hc hk hl ha hU hi ht x
  intro _ a ha B _ hi
  obtain ⟨v,hv,hf⟩ := all_front (E:=E) hs hc hk hl ha B
  refine ⟨fun t => t+v,strictMono_id.add_const _,fun _ ht => by positivity,?_⟩
  intro t ht x
  exact (hf U hU hi t ht x).trans (profile_mono ha (by linarith only [sq_nonneg t]) _)

#print axioms theorem51

end NonLocalLib.Application.E7Fifth
