module

public import NonLocalLib.Application.M5History
public import NonLocalLib.Application.M5Trapezoid
import Mathlib.Tactic.Positivity

/-!
# M5 · Existence, uniqueness and mesh-independent stability

Bates, Brown and Han (2009), Theorem 2.2, equations (8)–(10),
PDF pp. 2–3 (printed pp. 34–35).
https://www.math.ualberta.ca/ijnam/Volume-6-2009/No-1-09/2009-01-03.pdf

The estimate uses continuity on the offset rectangle and applies also
to signed kernels. No cancellation in the kernel row is used.
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.M5
open NonLocalLib.Kernel.TimeStep Set
namespace Rectangle

variable (m : Rectangle) (J f : Point → ℝ)

lemma advance_nonlocal :
    m.advance (m.interaction J) = spatial (m.row J) m.dt := by
  rw [m.interaction_eq]
  rfl

-- claim: M5-t2-2@1
/-- The bound depends only on the two continuous data, the domain
and the time horizon. It is uniform in all three grid sizes. -/
theorem nonlocalScheme (hf : ContinuousOn f m.domain) (hJ : ContinuousOn J m.offsets) :
    (∃! U, m.Solves (m.interaction J) f U) ∧
    ∀ U, m.Solves (m.interaction J) f U → ∀ k : Fin (m.K+1),
      m.maximum (U k) ≤ amplitude m.domain f *
        Real.exp (m.T * (2 * m.kernelBound J + 1)) := by
  refine ⟨m.existsUnique_history _ _,m.max_bound _ _ ?_⟩
  intro k i
  have hC := m.kernelBound_nonneg J hJ
  have hB := m.amplitude_nonneg hf
  have hs := (nonlocalStable (N := k.val) (m.row J) m.dt_pos.le hC
    (m.row_bound J hJ) (m.flow (m.interaction J) f) hB
    (m.initial_bound hf) (by
      intro n _
      rw [← m.advance_nonlocal]
      exact m.flow_step _ _ n)).2 i
  exact hs.trans (mul_le_mul_of_nonneg_left
    (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (m.time_le k) (by positivity))) hB)

#print axioms nonlocalScheme

end Rectangle
end NonLocalLib.Application.M5
