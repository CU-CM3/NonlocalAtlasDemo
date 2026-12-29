module

public import NonLocalLib.Application.P19MotionConvergence
public import NonLocalLib.Kernel.ForceTests
public import NonLocalLib.Kernel.ContinuousWork
public import NonLocalLib.Kernel.InitialWorkBound
import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section
open NonLocalLib.Kernel.Trajectory
open MeasureTheory Set Filter Topology
open scoped RealInnerProductSpace NNReal

namespace NonLocalLib.Application.P19.Steps

variable {d : ℕ} {D : Set (Space d)} {σ : Measure (Pair d)}
    {ρ T K : ℝ} {p : Law}
    {b db u : ℝ → Field D} {x w a g : ℕ → ℝ → Field D} {x₀ w₀ : Field D}

-- claim: P19-t5-3@2
/-- The time argument for (5.11). Test the actual force of the full energy
counting both orientations, and construct a weakly continuous representative.
Both spatial energy comparisons are separate inputs. This does not equate
the full energy with the energy based at interior points. -/
theorem pointwiseWork (J : Setting D σ p K)
    (hρ : 0 < ρ) (hT : 0 < T)
    (hb : ∀ t ∈ Icc 0 T, HasDerivWithinAt b (db t) (Icc 0 T) t)
    (hd : ContinuousOn db (Icc 0 T))
    (m : ∀ n, Motion ρ T b (fullEnergy σ p (step n)) (x n) (w n) (a n) (g n))
    (h₀ : ∀ n, x n 0 = x₀) (hv : ∀ n, w n 0 = w₀)
    (hx : ∀ t ∈ Icc 0 T, Tendsto (fun n => x n t) atTop (𝓝 (u t)))
    (G : Field D → ℝ)
    (hi : ∀ c > G x₀, ∀ᶠ n in atTop, fullEnergy σ p (step n) x₀ < c)
    (hl : ∀ t ∈ Icc 0 T, ∀ c < G (u t), ∀ᶠ n in atTop, c < fullEnergy σ p (step n) (x n t)) :
    ∃ z : ℝ → Field D, z 0 = w₀ ∧
      (∀ q : Field D, ContinuousOn (fun r => ⟪z r,q⟫) (Icc 0 T)) ∧
      (∀ ψ dψ : ℝ → Field D, ContinuousOn dψ (Icc 0 T) →
        (∀ t ∈ Icc 0 T, HasDerivWithinAt ψ (dψ t) (Icc 0 T) t) → ψ 0 = 0 → ψ T = 0 →
        (∫ t in Icc (0 : ℝ) T, ⟪z t,ψ t⟫) = -(∫ t in Icc (0 : ℝ) T, ⟪u t,dψ t⟫)) ∧
      ∀ t ∈ Icc 0 T,
        (∀ c < ‖z t‖^2, ∀ᶠ n in atTop, c < ‖w n t‖^2) ∧
        G (u t) + ρ / 2 * ‖z t‖ ^ 2 - ⟪b t,u t⟫ ≤
          G x₀ + ρ / 2 * ‖w₀‖ ^ 2 - ⟪b 0,x₀⟫ - ∫ s in (0 : ℝ)..t, ⟪db s,u s⟫ := by
  have hc : ContinuousOn b (Icc 0 T) := fun t ht => (hb t ht).continuousWithinAt
  obtain ⟨C,_,he⟩ := initialWorkBound hρ hc m h₀ hv hi
  have hs : Dense {v : Field D | ∃ l : ℝ≥0, Test σ v l} := by
    intro v
    apply Metric.mem_closure_iff.mpr
    intro ε ep
    obtain ⟨q,hq,r⟩ := J.dense v (ε/2) (half_pos ep)
    exact ⟨q,r,by rw [dist_eq_norm]; linarith⟩
  have : Fact ((2 : ENNReal) ≠ ⊤) := ⟨ENNReal.ofNat_ne_top⟩
  have : SecondCountableTopology (Field D) := inferInstance
  apply continuousWork hT hs _ hρ hb hd m he h₀ hv hi hx G hl
  apply testedAcceleration hρ hc m
  rintro q ⟨l,test⟩
  refine ⟨C + 2*K*((l:ℝ)^2 * (2 * ∫ z, supported D z ∂σ)),fun n s h => ?_⟩
  have bound : fullEnergy σ p (step n) (x n s) ≤ C :=
    (le_add_of_nonneg_right (mul_nonneg (half_pos hρ).le (sq_nonneg _))).trans (he n s h)
  exact test_force J.average J.kp J.tangent test J.domain
    (step_pos n) (J.finite _ (step_pos n)) (J.meas _ (step_pos n) _) (x n s) (g n s)
    bound ((m n).gradient s h)

#print axioms pointwiseWork
end NonLocalLib.Application.P19.Steps
