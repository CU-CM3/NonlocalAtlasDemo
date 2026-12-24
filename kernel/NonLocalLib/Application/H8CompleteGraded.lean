module

public import NonLocalLib.Application.H8CompleteGradedRegularity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# H8 · Graded convergence with explicit time dependence

Stynes, O'Riordan and Gracia (2017), DOI 10.1137/16M1082329,
(2.9), (3.2), (5.15), printed pp. 1061, 1063 and 1073.
For the growth allowed by (2.9b), we prove the maximum-norm
estimate at fixed T, with the dependence of the constant displayed.
An independent result assumes pure power decay of the first two
time derivatives and obtains a constant independent of T.

Neither form identifies these two regularity assumptions.
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.H8Complete.Graded
open NonLocalLib.Application.H8 Real Set NonLocalLib.Kernel.CaputoCell
open NonLocalLib.Kernel.CaputoInterpolation NonLocalLib.Kernel.L1Formula NonLocalLib.Kernel.MemoryStep

variable {n M N : ℕ} {α r L T p A B D : ℝ} {J : Jet} {c φ : ℝ → ℝ} {f : Field}

/-- The spatial and temporal truncation constants enter separately. -/
def constant (α p L r A B : ℝ) :=
  1 + p * (2*B) * (L^2/(8*p)) + gain α * timeConstant α r A

theorem constant_pos (ha : 0 < α) (ha' : α < 1) (hp : 0 < p)
    (hA : 0 ≤ A) (hB : 0 ≤ B) : 0 < constant α p L r A B := by
  have hg := gain_pos ha'
  have ht := timeConstant_nonneg (r := r) ha ha' hA
  unfold constant
  positivity

/-- Convert the local power n^(−β) to an allowance in the
comparison principle, using β ≤ rα and the oldest L1 weight. -/
theorem memory_allowance (ha : 0 < α) (ha' : α < 1) (hT : 0 < T) (hr : 1 ≤ r)
    (hD : 0 ≤ D) (hn : 0 < n) (hnN : n ≤ N) :
    D * (n:ℝ)^(-order α r) ≤ weight α (grid T r N) n 0 *
      (gain α * (D * (T^α * (N:ℝ)^(-order α r)))) := by
  have hg := gain_pos ha'
  have hN := hn.trans_le hnN
  have hz := grid_strict hT hr hN
  have hp := positive hT hr hN hn
  have hw := oldest ha ha' (fun _ _ hij _ => hz hij)
    (grid_zero T (zero_lt_one.trans_le hr) N) hn
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hw (by positivity))
  have hs := grade (r := r) (α := α) (β := order α r) hT hn hnN (min_le_right _ _)
  rw [div_mul_eq_mul_div, ← mul_assoc, mul_assoc _ (gain α), mul_comm (gain α),
    ← mul_assoc, mul_div_cancel_right₀ _ hg.ne', rpow_neg hp.le, inv_mul_eq_div,
    le_div_iff₀ (rpow_pos_of_pos hp _)]
  exact le_trans (le_of_eq (by ring)) (mul_le_mul_of_nonneg_left hs hD)

theorem merge {a b x y : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    a*x + b*y ≤ (1+a+b)*(x+y) := by
  linarith [mul_nonneg ha hy, mul_nonneg hb hx]

/-- Non-asymptotic graded bound with the derivative envelope
kept explicit. Includes existence and uniqueness of the array. -/
theorem graded_estimate (P : Problem α p L T c φ f J) (S : Spatial L T B J)
    (hr : 1 ≤ r) (hA : 0 ≤ A) (H : PowerTime α L T A J)
    (hM : 0 < M) (hN : 0 < N) :
    (∃! V : Table M N, Scheme α p (L/M) (grid T r N) c φ f V) ∧
    ∀ V : Table M N, Scheme α p (L/M) (grid T r N) c φ f V →
      maximum (L/M) (grid T r N) J.u V ≤
        constant α p L r A B * ((L/M)^2 + T^α * (N:ℝ)^(-order α r)) := by
  have hz := grid_strict P.horizon hr hN
  have hz₀ := grid_zero T (zero_lt_one.trans_le hr) N
  have hzN : grid T r N N = T := grid_end hN
  have hc : ∀ i : Sites M, 0 ≤ c (point (L/M) i) :=
    fun i => P.nonnegative _ (position hM P.length i)
  refine ⟨solvable P.order P.order_lt hz₀ hz P.diffusivity hc, ?_⟩
  intro V HV
  let R := p*(2*B*(L/M)^2)
  let D := timeConstant α r A
  let Q := gain α * (D * (T^α * (N:ℝ)^(-order α r)))
  have hD : 0 ≤ D := timeConstant_nonneg P.order P.order_lt hA
  have hT := P.horizon
  have hp := P.diffusivity
  have hB := S.nonneg
  have hg := gain_pos P.order_lt
  have hR : 0 ≤ R := by unfold R; positivity
  have hQ : 0 ≤ Q := by unfold Q; positivity
  have hres : ∀ n, 0 < n → n ≤ N → ∀ i ∈ inside M,
      |lineOp (weight α (grid T r N)) p (L/M) left right (fun j => c (point (L/M) j))
          (sample (L/M) (grid T r N) J.u) n i -
        lineOp (weight α (grid T r N)) p (L/M) left right (fun j => c (point (L/M) j))
          (lift V) n i| ≤ R + weight α (grid T r N) n 0 * Q := by
    intro n hn hnN i hi
    rw [HV.equation n hn hnN i hi]
    have he := time_error P.order P.order_lt hT hr hN hn hnN (H _ (position hM P.length i))
    have hs := level hz₀ hz hzN hn hnN
    refine (P.consistency S hM hs hi he).trans ?_
    rw [add_comm]
    exact add_le_add le_rfl (memory_allowance P.order P.order_lt hT hr hD hn hnN)
  have hb := comparison P.order P.order_lt hz₀ hz hp P.length hM hc hR hQ
    (P.initial_match hM hz₀ HV) (P.sides_match hM hz₀ hz hzN HV) hres
  refine (maximum_le hb).trans ?_
  have h := merge (show 0 ≤ p*(2*B)*(L^2/(8*p)) by positivity)
    (mul_nonneg hg.le hD) (sq_nonneg (L/M)) (show 0 ≤ T^α * (N:ℝ)^(-order α r) by positivity)
  unfold R Q
  exact le_trans (le_of_eq (by ring)) h

/-- With fixed pure-power derivative bounds, a single constant
works simultaneously for all horizons and all positive M,N. -/
theorem power_decay (ha : 0 < α) (ha' : α < 1) (hp : 0 < p)
    (hr : 1 ≤ r) (hA : 0 ≤ A) (hB : 0 ≤ B) :
    ∃ C : ℝ, 0 < C ∧ ∀ (T : ℝ) (c φ : ℝ → ℝ) (f : Field) (J : Jet),
      Problem α p L T c φ f J → Spatial L T B J → PowerTime α L T A J →
      ∀ M N : ℕ, 0 < M → 0 < N →
      (∃! V : Table M N, Scheme α p (L/M) (grid T r N) c φ f V) ∧
      ∀ V : Table M N, Scheme α p (L/M) (grid T r N) c φ f V →
        maximum (L/M) (grid T r N) J.u V ≤ C * ((L/M)^2 + T^α * (N:ℝ)^(-order α r)) :=
  ⟨constant α p L r A B, constant_pos ha ha' hp hA hB,
    fun _ _ _ _ _ P S H _ _ hM hN => graded_estimate P S hr hA H hM hN⟩

-- claim: H8-t5-3@2
/-- Fixed-horizon form of (5.15) with the growth from (2.9b).
The prefactor includes A times 1+max(T^(1−α), T^(2−α)).
This proves the full grid rate for each fixed T. Uniformity
over unbounded horizons is outside this statement. -/
theorem fixed_horizon (P : Problem α p L T c φ f J) (S : Spatial L T B J)
    (hr : 1 ≤ r) (H : WeakTime α L T A J) :
    ∀ M N : ℕ, 0 < M → 0 < N →
      (∃! V : Table M N, Scheme α p (L/M) (grid T r N) c φ f V) ∧
      ∀ V : Table M N, Scheme α p (L/M) (grid T r N) c φ f V →
        maximum (L/M) (grid T r N) J.u V ≤
          constant α p L r (envelope α T A) B * ((L/M)^2 + T^α * (N:ℝ)^(-order α r)) :=
  fun _ _ hM hN => graded_estimate P S hr (envelope_nonneg P.horizon H.nonneg)
    (H.power P) hM hN

#print axioms power_decay
#print axioms fixed_horizon

end NonLocalLib.Application.H8Complete.Graded
