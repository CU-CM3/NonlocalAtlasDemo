module

public import NonLocalLib.Application.T2Consistency
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# T2 · Finite-rate upwind transport and the local shift limit

The solution and the rate of convergence on a dense class are
derived from the integral generator. The final uniform convergence
holds for all L¹ data. It concerns g(a,b)=a, not every monotone flux.
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.T2.Upwind
open Set MeasureTheory NonLocalLib.Kernel.LinearEvolution NonLocalLib.Kernel.Semigroup

-- claim: T2-result-1@2
/-- The linear upwind specialization of (1.3), §4.4. The total
rates need not stay bounded as the first-moment-normalized kernels
concentrate at zero. -/
theorem transport (u : X) :
    (∀ μ : Measure ℝ, ∀ [IsFiniteMeasure μ],
      Mild (generator μ) u (evolve (generator μ) u) ∧
      (∀ w, Mild (generator μ) u w → EqOn w (evolve (generator μ) u) (Ici 0)) ∧
      (∀ v t, 0 ≤ t →
        ‖evolve (generator μ) u t - evolve (generator μ) v t‖ ≤ ‖u - v‖)) ∧
    ∀ T : ℝ, 0 ≤ T → ∀ ε : ℝ, 0 < ε → ∃ r : ℝ, 0 < r ∧
      ∀ δ : ℝ, δ ≤ r → ∀ μ : Measure ℝ, ∀ [IsFiniteMeasure μ], Rate μ δ →
      ∀ t ∈ Icc 0 T, ‖evolve (generator μ) u t - shift t u‖ < ε := by
  constructor
  · intro μ _
    refine ⟨evolves _ _,fun _ w => w.unique,?_⟩
    intro v t ht
    rw [evolve,evolve,← map_sub]
    exact contraction μ _ ht
  intro T hT ε he
  obtain ⟨v,d,hv,near⟩ := tangent_dense u (show 0 < ε/4 by positivity)
  let B := ε/(4*(1+T))
  have pos : 0 < B := by unfold B; positivity
  have hB : B * (4*(1+T)) = ε := div_mul_cancel₀ _ (by positivity)
  obtain ⟨r,hr,b⟩ := small_move d pos
  refine ⟨r,hr,?_⟩
  intro δ hδ μ _ p t ht
  have z := smooth_error p hδ hv b ht.1
  have above := mul_le_mul_of_nonneg_right ht.2 pos.le
  have l : ‖evolve (generator μ) u t - evolve (generator μ) v t‖ ≤ ε/4 := by
    rw [evolve,evolve,← map_sub]
    exact (contraction μ _ ht.1).trans (by rw [norm_sub_rev]; exact near)
  have r' : ‖shift t v - shift t u‖ ≤ ε/4 := by
    rw [← map_sub,LinearIsometry.norm_map]
    exact near
  have tri (a b c : X) : ‖a-c‖ ≤ ‖a-b‖ + ‖b-c‖ := by
    simpa only [dist_eq_norm] using dist_triangle a b c
  have mid : ‖evolve (generator μ) u t - shift t v‖ ≤ ε/4 + t*B :=
    (tri _ (evolve (generator μ) v t) _).trans (add_le_add l z)
  calc
    _ ≤ ε/4 + t*B + ε/4 := (tri _ (shift t v) _).trans (add_le_add mid r')
    _ < ε := by linarith only [hB,above,he,pos]

#print axioms transport
end NonLocalLib.Application.T2.Upwind
