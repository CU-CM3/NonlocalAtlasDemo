module

public import NonLocalLib.Kernel.PhaseStep
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Tactic.Positivity

/-!
# P12 · Error of the velocity-first bond model

Jha and Lipton, SIAM J. Numer. Anal. 56 (2018), §3. The states
are pairs of reconstructed vector L² fields. The projected reference
and true solution samples are kept distinct.
-/

@[expose] public section

open MeasureTheory NonLocalLib.Kernel.PhaseStep

noncomputable section

namespace NonLocalLib.Application.P12

abbrev Space (d : ℕ) := EuclideanSpace ℝ (Fin d)
abbrev Field {d : ℕ} (D : Set (Space d)) := Lp (Space d) 2 (volume.restrict D)

-- claim: P12-t3@2
/-- Theorem 3, p. 913. For the velocity-first scheme (14)–(15), prove a
bound uniform in the time index with the factor in (17) and a separate
projection term. Uses the sampled force estimate (41), a combined local
residual bound and a projection bound as inputs. The initial discrepancy
is zero relative to the projection. The spatial integral estimates and
derivation of consistency from the solution regularity remain separate. -/
theorem forwardError {d N : ℕ} {D : Set (Space d)}
    (G : Field D → Field D) (b : ℕ → Field D)
    (u p w : ℕ → Field D × Field D) {τ h γ ε T C Ct Cs I : ℝ}
    (hτ : 0 ≤ τ) (hh : 0 ≤ h) (hε : 0 < ε) (hC : 0 ≤ C)
    (ht : 0 ≤ Ct) (hs : 0 ≤ Cs) (hT : (N : ℝ) * τ ≤ T)
    (h0 : u 0 = p 0)
    (hu : ∀ k < N, (u (k+1)).1 = (u k).1 + τ • (u (k+1)).2)
    (hv : ∀ k < N, (u (k+1)).2 = (u k).2 + τ • (-G (u k).1 + b k))
    (hf : ∀ k < N, ‖G (u k).1 - G (p k).1‖ ≤
      6 * C / ε ^ 2 * ‖(u k).1 - (p k).1‖)
    (hd : ∀ k < N, defect τ (fun x => -G x + b k) (p k) (p (k+1)) ≤
      τ * (Ct * τ + Cs * h ^ γ / ε ^ 2))
    (hw : ∀ k ≤ N, error (p k) (w k) ≤ I * h ^ γ) :
    ∀ n ≤ N, error (u n) (w n) ≤ I * h ^ γ +
      Real.exp (T * (1 + 6 * C / ε ^ 2)) * (T * (Ct * τ + Cs * h ^ γ / ε ^ 2)) := by
  let A := fun (k : ℕ) (x : Field D) => -G x + b k
  have hstep (k : ℕ) (hk : k < N) : u (k+1) = step τ (A k) (u k) := by
    apply Prod.ext
    · rw [hu k hk, hv k hk]
      rfl
    · exact hv k hk
  have hforce (k : ℕ) (hk : k < N) : ‖A k (u k).1 - A k (p k).1‖ ≤
      6 * C / ε ^ 2 * ‖(u k).1 - (p k).1‖ := by
    rw [show A k (u k).1 - A k (p k).1 = -(G (u k).1 - G (p k).1) by
      simp only [A, add_sub_add_right_eq_sub, neg_sub, neg_sub_neg], norm_neg]
    exact hf k hk
  have hb := uniform hτ (by positivity : 0 ≤ 6 * C / ε ^ 2)
    (by positivity : 0 ≤ Ct * τ + Cs * h ^ γ / ε ^ 2) hT hstep hforce hd hw
  simpa only [h0, error, sub_self, norm_zero, zero_add] using hb

#print axioms forwardError

end NonLocalLib.Application.P12
