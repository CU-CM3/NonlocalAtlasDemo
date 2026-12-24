module

public import NonLocalLib.Kernel.SignedRows
public import NonLocalLib.Application.L1
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# L1 · Inversion on a closed space of admissible L² states

You et al., arXiv:2005.10076v1, (3.4) and (3.10). Both kernels
here are integrable, as for the finite Bernstein representations
in (3.11)–(3.12). The proof constructs both weak forms from the
two kernels and the ambient measure.
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.L1.Constrained
open MeasureTheory Filter Set
open scoped RealInnerProductSpace Topology

open NonLocalLib.Kernel.KernelPerturbation
variable {X : Type*} [MeasurableSpace X] {μ : Measure X} [SFinite μ]
variable {ρ k : X → X → ℝ} {A G B C κ : ℝ}

def restricted (r : Rows μ k A G) (W : Submodule ℝ (Lp ℝ 2 μ)) :
    W →L[ℝ] W →L[ℝ] ℝ :=
  ((r.continuousForm.comp W.subtypeL).flip.comp W.subtypeL).flip

theorem restricted_apply (r : Rows μ k A G) (W : Submodule ℝ (Lp ℝ 2 μ)) (u v : W) :
    restricted r W u v = pairIntegral k u.val v.val := rfl

omit [SFinite μ] in
theorem norm_eq (u : Lp ℝ 2 μ) : ‖u‖^2 = ∫ x, (u x)^2 ∂μ := by
  rw [← real_inner_self_eq_norm_sq,L2.inner_def]
  simp only [Real.inner_apply,sq]

def weakForm (μ : Measure X) (ρ k : X → X → ℝ) (u v : Lp ℝ 2 μ) :=
  ∫ p, (ρ p.1 p.2 + k p.1 p.2) * (u p.1-u p.2) * (v p.1-v p.2) ∂μ.prod μ

theorem lift_form (r : Rows μ ρ B C) (q : Rows μ k A G)
    (W : Submodule ℝ (Lp ℝ 2 μ)) (u v : W) :
    weakForm μ ρ k u.val v.val = restricted r W u v + restricted q W u v := by
  change _ = pairIntegral ρ u.val v.val + pairIntegral k u.val v.val
  unfold pairIntegral weakForm
  rw [← integral_add (r.crossEntry_integrable u.val v.val) (q.crossEntry_integrable u.val v.val)]
  apply integral_congr_ae
  apply ae_of_all
  intro p
  unfold crossEntry
  ring

theorem invertible (r : Rows μ ρ B C) (q : Rows μ k A G)
    (W : Submodule ℝ (Lp ℝ 2 μ)) (closed : IsClosed (W : Set (Lp ℝ 2 μ)))
    (hk : 0 < κ) (hn : 0 ≤ A + G) (budget : A + G < 1 / (2*κ))
    (base : ∀ u : W, (∫ x, ((u.val) x)^2 ∂μ) ≤ κ * energy μ ρ u.val)
    (f : StrongDual ℝ W) :
    (∃! u : W, ∀ v : W, weakForm μ ρ k u.val v.val = f v) ∧
      ∀ u : W, (∀ v : W, weakForm μ ρ k u.val v.val = f v) →
        ‖u‖ ≤ ‖f‖ / ((1 - 2*(A+G)*κ) * κ⁻¹) := by
  let _ : CompleteSpace W := closed.completeSpace_coe
  have a : Model μ k (fun u : W => ⇑u.val) (restricted r W) (restricted q W) κ⁻¹ κ := by
    refine ⟨fun u => (Lp.stronglyMeasurable u.val).measurable,
      fun u => (Lp.memLp u.val).integrable_sq, ?_, ?_, ?_⟩
    · intro u
      rw [restricted_apply,selfEntry,inv_mul_le_iff₀ hk]
      change ‖u.val‖^2 ≤ _
      rw [norm_eq]
      exact base u
    · intro u
      rw [restricted_apply,selfEntry]
      exact base u
    intro u
    rw [restricted_apply,selfEntry]
  simp only [lift_form r q W]
  exact strictSolvability a q (by positivity) hk hn budget f

end NonLocalLib.Application.L1.Constrained
