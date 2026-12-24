module

public import NonLocalLib.Application.H8CompleteGradedTime
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# H8 · Time regularity and explicit horizon dependence

The bounds (2.9b) on printed p. 1061 have a constant term as
well as a power of time. For a fixed T we absorb that term into
a power envelope, keeping the resulting dependence on T visible.
For a pure power envelope this conversion is unnecessary.
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.H8Complete.Graded
open NonLocalLib.Application.H8 Real Set NonLocalLib.Kernel.CaputoCell
open NonLocalLib.Kernel.CaputoInterpolation NonLocalLib.Kernel.L1Formula NonLocalLib.Kernel.MemoryStep

/-- Time regularity from (2.9b) needed for the consistency proof.
Only positive times are used for the derivatives. -/
structure WeakTime (α L T A : ℝ) (J : Jet) : Prop where
  nonneg : 0 ≤ A
  slope : ∀ x ∈ Icc 0 L, ContinuousOn (J.ut x) (Ioc 0 T)
  deriv : ∀ x ∈ Icc 0 L, ∀ s ∈ Ioo 0 T, HasDerivAt (J.u x) (J.ut x s) s
  second : ∀ x ∈ Icc 0 L, ∀ s ∈ Ioo 0 T, HasDerivAt (J.ut x) (J.utt x s) s
  slope_bound : ∀ x ∈ Icc 0 L, ∀ s ∈ Ioc 0 T, |J.ut x s| ≤ A*(1+s^(α-1))
  second_bound : ∀ x ∈ Icc 0 L, ∀ s ∈ Ioo 0 T, |J.utt x s| ≤ A*(1+s^(α-2))

/-- Pure power bounds used in the horizon-independent estimate. -/
def PowerTime (α L T A : ℝ) (J : Jet) : Prop :=
  ∀ x ∈ Icc 0 L, Layer α T A (J.u x) (J.ut x) (J.utt x)

/-- Explicit conversion of both bounds on 0 < t ≤ T. -/
def envelope (α T A : ℝ) := A * (1 + max (T^(1-α)) (T^(2-α)))

variable {n N : ℕ} {α r L T p A : ℝ} {J : Jet} {c φ : ℝ → ℝ} {f : Field}

theorem absorb_constant {s q : ℝ} (hq : 0 ≤ q) (hs : 0 < s) (ht : s ≤ T) :
    1 + s^(-q) ≤ (1 + T^q) * s^(-q) := by
  rw [add_mul, one_mul, add_comm]
  apply add_le_add le_rfl
  rw [Real.rpow_neg hs.le, ← div_eq_mul_inv, one_le_div (rpow_pos_of_pos hs _)]
  exact rpow_le_rpow hs.le ht hq

theorem envelope_nonneg (ht : 0 < T) (hA : 0 ≤ A) : 0 ≤ envelope α T A := by
  unfold envelope
  positivity

theorem WeakTime.power (H : WeakTime α L T A J) (P : Problem α p L T c φ f J) :
    PowerTime α L T (envelope α T A) J := by
  intro x hx
  have ha := P.order_lt
  refine ⟨envelope_nonneg P.horizon H.nonneg, P.value.in_time hx,
    H.slope _ hx, H.deriv _ hx, H.second _ hx, ?_, ?_⟩
  · intro s hs
    refine (H.slope_bound x hx s hs).trans ?_
    unfold envelope
    rw [mul_assoc, show α-1 = -(1-α) by ring]
    apply mul_le_mul_of_nonneg_left _ H.nonneg
    exact (absorb_constant (sub_nonneg.mpr ha.le) hs.1 hs.2).trans
      (mul_le_mul_of_nonneg_right (add_le_add le_rfl (le_max_left _ _))
        (rpow_nonneg hs.1.le _))
  · intro s hs
    refine (H.second_bound x hx s hs).trans ?_
    unfold envelope
    rw [mul_assoc, show α-2 = -(2-α) by ring]
    apply mul_le_mul_of_nonneg_left _ H.nonneg
    exact (absorb_constant (show 0 ≤ 2-α by linarith) hs.1 hs.2.le).trans
      (mul_le_mul_of_nonneg_right (add_le_add le_rfl (le_max_right _ _))
        (rpow_nonneg hs.1.le _))

/-- The fixed-horizon version of Lemma 5.2 with its constant
displayed. The Caputo derivative and L1 formula use (1.1) and
(3.1), including the very first time step. -/
theorem fixed_time_error (P : Problem α p L T c φ f J) (H : WeakTime α L T A J)
    (hr : 1 ≤ r) (hN : 0 < N) (hn : 0 < n) (hnN : n ≤ N)
    {x : ℝ} (hx : x ∈ Icc 0 L) :
    |difference (weight α (grid T r N) n) (fun k => J.u x (grid T r N k)) n -
      caputo α (grid T r N n) (J.ut x)| ≤
      timeConstant α r (envelope α T A) * (n:ℝ)^(-order α r) :=
  time_error P.order P.order_lt P.horizon hr hN hn hnN (H.power P x hx)

#print axioms fixed_time_error

end NonLocalLib.Application.H8Complete.Graded
