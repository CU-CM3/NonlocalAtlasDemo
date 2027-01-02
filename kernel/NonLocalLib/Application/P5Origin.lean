module

public import NonLocalLib.Application.P5Equilibrium
public import NonLocalLib.Application.P5Displacement
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# P5 · The origin is never a coupling resonance

The ordinary spectrum and the exceptional parameters of (4.3) differ
even for F₀ identically zero. Work directly on a nontrivial test patch.
-/

@[expose] public section
noncomputable section

namespace NonLocalLib.Application.P5

open MeasureTheory Filter Topology Metric Set
open scoped ENNReal NNReal RealInnerProductSpace Classical

open NonLocalLib.Kernel NonLocalLib.Kernel.BondMinimum

variable {d : ℕ} {Ω U : Set (V d)} {ρ : ℝ → ℝ}

open SignedEquilibrium

theorem zero_signed (d : ℕ) : Signed d 0 :=
  ⟨measurable_const,integrable_zero _ _ _⟩

theorem negativeF_zero (u v : H Ω) : negativeF 0 u v = 0 := by
  simp [negativeF,perturbation]

-- claim: P5-result-1@2
/-- Theorem 4.3 versus (4.3), p. 177. For a zero perturbation the
usual L² operator is zero and its spectrum contains zero. Every load
still has a unique solution at coupling zero. -/
theorem origin [NeZero d] (h : Region Ω U ρ) (hu : (interior U).Nonempty) :
    (∀ (z : H Ω) (v : State Ω U ρ),
      paired ρ (J Ω U ρ 0) (J Ω U ρ v) = negativeF 0 z (J Ω U ρ v)) ∧
    (0:ℝ) ∈ spectrum ℝ (0 : H Ω →L[ℝ] H Ω) ∧
    ¬Resonant (0 : H Ω →L[ℝ] H Ω) 0 ∧
    ∀ b : StrongDual ℝ (State Ω U ρ), ∃! u, ∀ v,
      paired ρ (J Ω U ρ u) (J Ω U ρ v) = b v := by
  refine ⟨?_,?_,fun ht => ht.1 rfl,?_⟩
  · intro z v
    rw [← h.pairing,map_zero,inner_zero_left,negativeF_zero]
  · obtain ⟨v,hv⟩ := h.nonzero hu
    by_contra hn
    rw [spectrum.zero_notMem_iff,ContinuousLinearMap.isUnit_iff_bijective] at hn
    exact hv (hn.1 (show (0 : H Ω →L[ℝ] H Ω) (disp Ω U ρ v) =
        (0 : H Ω →L[ℝ] H Ω) 0 from rfl))
  intro b
  obtain ⟨δ,hδ,hs⟩ := (h.linear (zero_signed d)).2
  obtain ⟨u,⟨he,hm⟩,_⟩ := hs 0 (by rwa [abs_zero]) b
  simp only [zero_mul,add_zero] at he hm
  refine ⟨u,he,fun y hy => ?_⟩
  have hs' (z v : State Ω U ρ) :
      paired ρ (J Ω U ρ z) (J Ω U ρ v) = paired ρ (J Ω U ρ v) (J Ω U ρ z) := by
    rw [← h.pairing,← h.pairing,real_inner_comm]
  by_contra hne
  have ht := hm y hne
  have heq := hs' u y
  rw [he,hy] at heq
  rw [he,hy] at ht
  linarith only [ht,heq]

#print axioms origin

end NonLocalLib.Application.P5
