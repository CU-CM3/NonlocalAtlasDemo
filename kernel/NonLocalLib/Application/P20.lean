module

public import NonLocalLib.Kernel.PhaseStep
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# P20 · State-based evolution in a pair of L² fields

Jha and Lipton, arXiv:1805.00296v2 (2018), §§4.2.1 and 4.2.5.
Retain separate bounds for the tensile and dilatational forces.
-/

@[expose] public section

open MeasureTheory NonLocalLib.Kernel.PhaseStep

noncomputable section

namespace NonLocalLib.Application.P20

abbrev Space (d : ℕ) := EuclideanSpace ℝ (Fin d)
abbrev Field {d : ℕ} (D : Set (Space d)) := Lp (Space d) 2 (volume.restrict D)

-- claim: P20-t3@1
/-- Theorem 3, pp. 10–11, (35)–(38). Combining two sampled force estimates
gives a uniform-in-time vector L² error bound for a state-based update.
The exponent uses the sum of the force constants. Projection and initial
errors are retained. Assumes the component bounds behind (77), a local
consistency rate and a projection rate. The constitutive and quadrature
estimates establishing these inputs from the continuum problem are open. -/
theorem forwardError {d N : ℕ} {D : Set (Space d)}
    (F G : Field D → Field D) (b : ℕ → Field D)
    (u p w : ℕ → Field D × Field D) {τ h γ ε T Lt Ld Ct Cs I : ℝ}
    (hτ : 0 ≤ τ) (hh : 0 ≤ h) (hε : 0 < ε) (hlt : 0 ≤ Lt) (hld : 0 ≤ Ld)
    (ht : 0 ≤ Ct) (hs : 0 ≤ Cs) (hT : (N : ℝ) * τ ≤ T)
    (hu : ∀ k < N, (u (k+1)).1 = (u k).1 + τ • (u (k+1)).2)
    (hv : ∀ k < N, (u (k+1)).2 =
      (u k).2 + τ • (F (u k).1 + G (u k).1 + b k))
    (hf : ∀ k < N, ‖F (u k).1 - F (p k).1‖ ≤
      Lt / ε ^ 2 * ‖(u k).1 - (p k).1‖)
    (hg : ∀ k < N, ‖G (u k).1 - G (p k).1‖ ≤
      Ld / ε ^ 2 * ‖(u k).1 - (p k).1‖)
    (hd : ∀ k < N, defect τ (fun x => F x + G x + b k) (p k) (p (k+1)) ≤
      τ * (Ct * τ + Cs * h ^ γ / ε ^ 2))
    (hw : ∀ k ≤ N, error (p k) (w k) ≤ I * h ^ γ) :
    ∀ n ≤ N, error (u n) (w n) ≤ I * h ^ γ +
      Real.exp (T * (1 + (Lt + Ld) / ε ^ 2)) *
        (error (u 0) (p 0) + T * (Ct * τ + Cs * h ^ γ / ε ^ 2)) := by
  let A := fun (k : ℕ) (x : Field D) => F x + G x + b k
  have hstep (k : ℕ) (hk : k < N) : u (k+1) = step τ (A k) (u k) := by
    apply Prod.ext
    · rw [hu k hk, hv k hk]
      rfl
    · exact hv k hk
  have hforce (k : ℕ) (hk : k < N) : ‖A k (u k).1 - A k (p k).1‖ ≤
      (Lt + Ld) / ε ^ 2 * ‖(u k).1 - (p k).1‖ := by
    simp only [A, add_sub_add_right_eq_sub]
    rw [add_sub_add_comm]
    refine (norm_add_le _ _).trans ((add_le_add (hf k hk) (hg k hk)).trans_eq ?_)
    ring
  exact uniform hτ (by positivity : 0 ≤ (Lt + Ld) / ε ^ 2)
    (by positivity : 0 ≤ Ct * τ + Cs * h ^ γ / ε ^ 2) hT hstep hforce hd hw

#print axioms forwardError

end NonLocalLib.Application.P20
