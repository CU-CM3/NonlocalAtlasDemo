module

public import NonLocalLib.Kernel.ClipEnergy
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# I7 · Control regularity by iteration

An iteration of the state and adjoint gains works uniformly for
all fractional orders. No finite list of ranges of s is needed.
-/

public section

namespace NonLocalLib.Application.I7Regularity

open MeasureTheory NonLocalLib.Kernel.Optimality

-- claim: I7-result-3@2
/-- Theorem 3, pp. 7–8. Starting from an L² control, prove the
regularity exponent preceding (21) for all 0 < s < 1 by finitely
many state and adjoint steps. Fractional clipping uses an actual
difference-quotient estimate. Reg stands for the Sobolev scale, and
the hypotheses supply its monotonicity, the two applications of (19)
with the given data regularities, the difference-quotient description
below order one and endpoint H¹ clipping. The PDE estimates themselves
and the quantitative bound in (21) are not proved. -/
theorem bootstrap {X : Type*} [MeasurableSpace X] {μ : Measure X} [SFinite μ]
    (Reg : (X → ℝ) → ℝ → Prop) {u p z : X → ℝ} {a b α ε s : ℝ}
    (hs : 0 < s) (lt : s < 1) (_he : 0 < ε) (small : ε < 1 / 2)
    (hα : 0 < α) (mz : Measurable z)
    (proj : ∀ᵐ x ∂μ, z x = min b (max a (-p x / α)))
    (base : Reg z 0)
    (weaken : ∀ v r t, -s ≤ r → r ≤ t → Reg v t → Reg v r)
    (state : ∀ r, -s ≤ r → r ≤ max (-s) (1 / 2 - 3 * s - ε) →
      Reg z r → Reg u (s + min (s + r) (1 / 2 - ε)))
    (adjoint : ∀ r, -s ≤ r → r ≤ min (1 - 2 * s) (1 / 2 - s - ε) →
      Reg u r → Reg p (s + min (s + r) (1 / 2 - ε)))
    (fractional : ∀ r, 0 < r → r < 1 → ∃ w : X × X → ℝ,
      Measurable w ∧ (∀ q, 0 ≤ w q) ∧
      (Reg p r → Integrable (density w p) (μ.prod μ)) ∧
      (Integrable (density w z) (μ.prod μ) → Reg z r))
    (endpoint : Reg p 1 → Reg z 1) :
    Reg z (min 1 (1 / 2 + s - ε)) := by
  let β := max (-s) (1 / 2 - 3 * s - ε)
  let adjCap := min (1 - 2 * s) (1 / 2 - s - ε)
  let γ := min 1 (1 / 2 + s - ε)
  have pos : 0 < γ := lt_min zero_lt_one (by linarith only [small, hs])
  have one : γ ≤ 1 := min_le_left _ _
  have cap : γ ≤ 1 / 2 + s - ε := min_le_right _ _
  have aux : 1 / 2 - 3 * s - ε ≤ β := le_max_right _ _
  have gain (r : ℝ) (hr : 0 ≤ r) (reg : Reg z r) :
      Reg z (min γ (r + 4 * s)) := by
    let d := min r β
    let t := s + min (s + d) (1 / 2 - ε)
    let l := min adjCap t
    let q := min γ (r + 4 * s)
    have dlow : -s ≤ d := le_min ((neg_nonpos.mpr hs.le).trans hr) (le_max_left _ _)
    have tlow : 0 ≤ t := add_nonneg hs.le
      (le_min (by linarith only [dlow]) (by linarith only [small]))
    have llow : -s ≤ l := le_min
      (le_min (by linarith only [lt]) (by linarith only [small]))
      ((neg_nonpos.mpr hs.le).trans tlow)
    have hu : Reg u t := state d dlow (min_le_right _ _)
      (weaken z d r dlow (min_le_left _ _) reg)
    have hp := adjoint l llow (min_le_left _ _)
      (weaken u l t llow (min_le_right _ _) hu)
    have qg : q ≤ γ := min_le_left _ _
    have qr : q ≤ r + 4 * s := min_le_right _ _
    have qd : q - 4 * s ≤ d :=
      le_min (by linarith only [qr]) (by linarith only [cap, aux, qg])
    have qt : q - 2 * s ≤ t := by
      unfold t
      rw [← sub_le_iff_le_add']
      exact le_min (by linarith only [qd]) (by linarith only [qg, cap, hs])
    have ql : q - 2 * s ≤ l := le_min
      (le_min (by linarith only [qg, one]) (by linarith only [qg, cap])) qt
    have final : q ≤ s + min (s + l) (1 / 2 - ε) := by
      rw [← sub_le_iff_le_add']
      exact le_min (by linarith only [ql]) (by linarith only [qg, cap])
    have qp : 0 < q := lt_min pos (by positivity)
    have preg := weaken p q _ ((neg_nonpos.mpr hs.le).trans qp.le) final hp
    change Reg z q
    rcases (qg.trans one).eq_or_lt with eq | less
    · rw [eq] at preg ⊢
      exact endpoint preg
    obtain ⟨w, mw, pw, upper, lower⟩ := fractional q qp less
    exact lower (clip_integrable hα proj mz mw pw (upper preg)).1
  have iterate (n : ℕ) : Reg z (min γ (n * (4 * s))) := by
    induction n with
    | zero => simpa [min_eq_right pos.le] using base
    | succ n ih =>
      have g := gain _ (le_min pos.le (by positivity)) ih
      rw [Nat.cast_succ, add_mul, one_mul]
      rcases le_total γ (n * (4 * s)) with large | small'
      · rw [min_eq_left large] at g
        rw [min_eq_left (show γ ≤ γ + 4 * s by linarith only [hs])] at g
        rw [min_eq_left (by linarith only [large, hs])]
        exact g
      · rw [min_eq_right small'] at g
        exact g
  obtain ⟨n, hn⟩ := exists_nat_gt (γ / (4 * s))
  have hn' := (div_lt_iff₀ (by positivity : 0 < 4 * s)).mp hn
  simpa only [min_eq_left hn'.le] using iterate n

#print axioms bootstrap

end NonLocalLib.Application.I7Regularity
