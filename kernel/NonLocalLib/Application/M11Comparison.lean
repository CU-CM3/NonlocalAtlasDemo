module

public import NonLocalLib.Application.M11Obstruction
public import NonLocalLib.Kernel.DrivenUniqueness
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# M11, Theorem 3.2 and the space of the load

Compare solutions at equal initial mean with a spatial L² load. Both
uniform norms and the full bond contribution are controlled. The
terminal estimate with a dual load, necessary for the bound on p. 130,
fails even for zero initial data, zero graph and zero perturbation.
-/

@[expose] public section
noncomputable section

namespace NonLocalLib.Application.M11.Stability

open MeasureTheory Filter Topology Metric Set
open scoped ENNReal NNReal RealInnerProductSpace Classical

open Function

open NonLocalLib.Kernel ConservedPhase ViscousPhase RegionField RadialMass
open NonLocalLib.Application.M11.Limit

variable {d : ℕ}

def Estimate (D : Region d) (K : Kernel d) (γ : ℝ → ℝ → Prop)
    (P : Field D → Field D) (L τ T : ℝ) : Prop :=
  ∀ a b : Run D, Driven D K γ P τ T a → Driven D K γ P τ T b →
    Integrable (fun t => ‖a.g t-b.g t‖^2) (time T) ∧
    bill a b T = (∫ t, ‖a.g t-b.g t‖^2 ∂time T) ∧
    (∀ C, Poincare D C →
      FinitePhase.average (vol D) (a.u 0) = FinitePhase.average (vol D) (b.u 0) →
      ∀ s ∈ Icc 0 T, ∀ t ∈ Icc 0 T, dual D (a.u s-b.u s)^2 +
        τ * ‖a.u t-b.u t‖^2 + dissipation K a b T ≤ cap C τ T L a b) ∧
    (a.u 0 = b.u 0 → a.g =ᵐ[time T] b.g → EqOn a.u b.u (Icc 0 T) ∧
      ((∀ r s t, γ r s → γ r t → s = t) → a.m =ᵐ[time T] b.m ∧ a.q =ᵐ[time T] b.q))

theorem compare {D : Region d} {K : Kernel d} {γ : ℝ → ℝ → Prop}
    {P : Field D → Field D} {L τ T : ℝ} (ht : 0 < T) (hτ : 0 < τ)
    (hk : ∀ x y, 0 ≤ K x y) (hg : Nondecreasing γ) (hp : Perturbation P L) :
    Estimate D K γ P L τ T := by
  intro a b ha hb
  refine ⟨ha.forcing_int hb,bill_eq a b ht.le,?_,?_⟩
  · intro C hc hm s hs t h
    exact ha.equal_means hb ht.le hτ hc hm hk hg hp hs h
  intro h₀ hf
  obtain ⟨hu,hv⟩ := ha.identical hb ht.le hτ hk hg hp h₀ hf
  exact ⟨hu,ha.auxiliary hb hu hv hf⟩

-- claim: M11-t3-2@2
/-- The H estimate and uniqueness conclusions use the stated weak
equations. The counterexample meets the stronger solution conditions
of (3.11)–(3.16). No claim of general existence is required. -/
theorem load_spaces (hd : d = 2 ∨ d = 3) :
    Obstruction d ∧
    ∀ (D : Region d) (K : Kernel d) (γ : ℝ → ℝ → Prop) (π : ℝ → ℝ)
      (L : ℝ≥0) (τ T : ℝ), 0 < T → 0 < τ → (∀ x y, 0 ≤ K x y) → Nondecreasing γ →
      ∀ (h : LipschitzWith L π) (h₀ : π 0 = 0), Estimate D K γ (h.compLp h₀) L τ T := by
  refine ⟨dual_obstruction hd,?_⟩
  intro D K γ π L τ T ht hτ hk hg h h₀
  exact compare ht hτ hk hg ⟨L.2,h.norm_compLp_sub_le h₀⟩

#print axioms load_spaces

end NonLocalLib.Application.M11.Stability
