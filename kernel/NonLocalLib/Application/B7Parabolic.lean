module

public import NonLocalLib.Kernel.EvolutionBound
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# B7 · Energy and dual time derivative of a parabolic solution
-/

public section

open MeasureTheory Set NonLocalLib.Kernel.Evolution

namespace NonLocalLib.Application.B7Parabolic

-- claim: B7-t5-3@1
/-- Theorem 5.3, (5.5)–(5.7), pp. 22–23. From the weak equation,
the continuity and Gårding bounds and weighted integration by parts,
prove an explicit squared W estimate and vanishing of the solution
and dual derivative for homogeneous data. This gives uniqueness when
applied to differences. The evolution space, its Green identity and
the form bounds for the particular kernel are inputs. Construction
of a solution is separate. -/
theorem parabolic {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup H] [NormedSpace ℝ H] {m L M T : ℝ}
    (J : E →L[ℝ] H) (B : ℝ → E →L[ℝ] (E →L[ℝ] ℝ))
    (hm : 0 < m) (hL : 0 ≤ L)
    (bounded : ∀ t ∈ Ioo 0 T, ‖B t‖ ≤ M)
    (lower : ∀ t ∈ Ioo 0 T, ∀ v, m * ‖v‖ ^ 2 - L * ‖J v‖ ^ 2 ≤ B t v v)
    (u : ℝ → E) (D f : ℝ → (E →L[ℝ] ℝ)) (x y : H)
    (hu : IntegrableOn (fun t => ‖u t‖ ^ 2) (Ioo 0 T))
    (hd : IntegrableOn (fun t => ‖D t‖ ^ 2) (Ioo 0 T))
    (hf : IntegrableOn (fun t => ‖f t‖ ^ 2) (Ioo 0 T))
    (ht : IntegrableOn (tested J L u D) (Ioo 0 T))
    (green : (∫ t in Ioo 0 T, tested J L u D t) = weight L T * ‖y‖ ^ 2 - ‖x‖ ^ 2)
    (weak : ∀ᵐ t ∂volume.restrict (Ioo 0 T), D t + B t (u t) = f t) :
    (total T u + total T D ≤
      (1 + 2 * M ^ 2) * ((total T f + m * ‖x‖ ^ 2) / (weight L T * m ^ 2)) +
        2 * total T f) ∧
    (x = 0 → f =ᵐ[volume.restrict (Ioo 0 T)] 0 →
      ∀ᵐ t ∂volume.restrict (Ioo 0 T), u t = 0 ∧ D t = 0) := by
  have base : -‖x‖ ^ 2 ≤ ∫ t in Ioo 0 T, tested J L u D t := by
    rw [green]
    have hw : 0 ≤ weight L T := (Real.exp_pos _).le
    linarith only [mul_nonneg hw (sq_nonneg ‖y‖)]
  have h := estimate J B hm hL bounded lower u D f x hu hd hf ht base weak
  refine ⟨h, ?_⟩
  intro init force
  have rhs : total T f = 0 := by
    apply (integral_eq_zero_iff_of_nonneg (fun _ => sq_nonneg _) hf.integrable).mpr
    filter_upwards [force] with t eq
    simp [eq]
  rw [rhs, init] at h
  simp at h
  have posU : 0 ≤ total T u := integral_nonneg fun _ => sq_nonneg _
  have posD : 0 ≤ total T D := integral_nonneg fun _ => sq_nonneg _
  have eu := (integral_eq_zero_iff_of_nonneg (fun _ => sq_nonneg _) hu.integrable).mp
    (show total T u = 0 by linarith only [posU, posD, h])
  have ed := (integral_eq_zero_iff_of_nonneg (fun _ => sq_nonneg _) hd.integrable).mp
    (show total T D = 0 by linarith only [posU, posD, h])
  filter_upwards [eu, ed] with t et dt
  exact ⟨norm_eq_zero.mp (sq_eq_zero_iff.mp et), norm_eq_zero.mp (sq_eq_zero_iff.mp dt)⟩

#print axioms parabolic

end NonLocalLib.Application.B7Parabolic
