module

public import Mathlib.Analysis.Calculus.SmoothSeries
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# H8 · The positive-time estimate in (2.9b)

Stynes, O'Riordan and Gracia (2017), PDF pp. 5–6. This argument
only concerns the temporal part of Theorem 2.1.
-/

public section
namespace NonLocalLib.Application.H8Series
open Real Set

variable {u v w : ℕ → ℝ → ℝ} {C : ℕ → ℝ} {t T α σ : ℝ}

/-- Summing a uniformly weighted family of mode estimates. -/
theorem sum_bound {A : ℝ} {f : ℕ → ℝ}
    (hs : Summable C) (h : ∀ n, ‖f n‖ ≤ C n * A) :
    Summable f ∧ ‖∑' n, f n‖ ≤ (∑' n, C n) * A := by
  have hc := hs.mul_right A
  have hf : Summable (fun n => ‖f n‖) :=
    Summable.of_nonneg_of_le (fun n => norm_nonneg _) h hc
  refine ⟨hf.of_norm, (norm_tsum_le_tsum_norm hf).trans ?_⟩
  simpa only [tsum_mul_right] using hf.tsum_le_tsum h hc

/-- Restriction to (t/2,T) turns a singular bound at zero into
a locally uniform summable estimate on the derivatives. -/
theorem local_derivative (hσ : σ ≤ 0) (ht : t ∈ Ioo 0 T)
    (hs : Summable C) (hc : ∀ n, 0 ≤ C n) (hu : Summable (fun n => u n t))
    (hd : ∀ n s, s ∈ Ioo 0 T → HasDerivAt (u n) (v n s) s)
    (hv : ∀ n s, s ∈ Ioo 0 T → ‖v n s‖ ≤ C n * (1+s^σ)) :
    HasDerivAt (fun s => ∑' n, u n s) (∑' n, v n t) t := by
  have ht' : t ∈ Ioo (t/2) T := ⟨by linarith [ht.1], ht.2⟩
  have hp := half_pos ht.1
  have sub : Ioo (t/2) T ⊆ Ioo 0 T := fun _ h => ⟨hp.trans h.1,h.2⟩
  refine hasDerivAt_tsum_of_isPreconnected
    (hs.mul_right (1+(t/2)^σ)) isOpen_Ioo isPreconnected_Ioo
    (fun n s h => hd n s (sub h)) ?_ ht' hu ht'
  intro n s h
  exact (hv n s (sub h)).trans (mul_le_mul_of_nonneg_left
    (add_le_add_right (rpow_le_rpow_of_nonpos hp h.1.le hσ) _) (hc n))

-- claim: H8-t2-1@2
/-- Under summable mode estimates, differentiate the series twice
at an interior positive time and recover the two singular powers
of (2.9b). The modal representation, eigenfunction estimates and
summability from the data must be proved separately. No assertion
about third or fourth spatial derivatives is made. -/
theorem time_bounds (ha : α < 1) (ht : t ∈ Ioo 0 T)
    (hs : Summable C) (hc : ∀ n, 0 ≤ C n) (hu : Summable (fun n => u n t))
    (hd : ∀ n s, s ∈ Ioo 0 T → HasDerivAt (u n) (v n s) s)
    (hd' : ∀ n s, s ∈ Ioo 0 T → HasDerivAt (v n) (w n s) s)
    (hv : ∀ n s, s ∈ Ioo 0 T → ‖v n s‖ ≤ C n * (1+s^(α-1)))
    (hw : ∀ n s, s ∈ Ioo 0 T → ‖w n s‖ ≤ C n * (1+s^(α-2))) :
    HasDerivAt (fun s => ∑' n, u n s) (∑' n, v n t) t ∧
    HasDerivAt (fun s => ∑' n, v n s) (∑' n, w n t) t ∧
    ‖∑' n, v n t‖ ≤ (∑' n, C n) * (1+t^(α-1)) ∧
    ‖∑' n, w n t‖ ≤ (∑' n, C n) * (1+t^(α-2)) := by
  have h := sum_bound hs (f := fun n => v n t) (fun n => hv n t ht)
  exact ⟨local_derivative (sub_nonpos.mpr ha.le) ht hs hc hu hd hv,
    local_derivative (show α-2 ≤ 0 by linarith) ht hs hc h.1 hd' hw,
    h.2, (sum_bound hs (f := fun n => w n t) (fun n => hw n t ht)).2⟩

#print axioms time_bounds

end NonLocalLib.Application.H8Series
