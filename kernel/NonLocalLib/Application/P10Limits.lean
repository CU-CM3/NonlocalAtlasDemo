module

public import NonLocalLib.Kernel.SecondOrder
public import NonLocalLib.Kernel.Convergence
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

@[expose] public section
noncomputable section

open Set Filter Topology MeasureTheory NonLocalLib.Kernel
open NonLocalLib.Kernel.LinearEvolution NonLocalLib.Kernel.SecondOrder

namespace NonLocalLib.Application.P10Limits

variable {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {T C : ℝ}

-- claim: P10-t2-10@1
/-- Part (1) of Theorem 2.10, from (2.6). Let Fₙ and F map time tests
to the corresponding integrated convolutions. Uniform Young bounds
extend strong convergence from the dense family selected by diagonalization
to every continuous time test, on the same subsequence. Existence of the
subsequence on the dense family and part (2) are not proved here. -/
theorem denseTimeTests {D : Set X} (hd : Dense D)
    {F : ℕ → X →L[ℝ] Y} {G : X →L[ℝ] Y}
    (hf : ∀ n, ‖F n‖ ≤ C) (hg : ∀ x ∈ D, Tendsto (fun n => F n x) atTop (𝓝 (G x)))
    (x : X) : Tendsto (fun n => F n x) atTop (𝓝 (G x)) := by
  have hc := (norm_nonneg _).trans (hf 0)
  rw [Metric.tendsto_nhds]
  intro δ hδ
  let K := C + ‖G‖ + 1
  have hK : 0 < K := by unfold K; positivity
  obtain ⟨y, hxy, hy⟩ := Metric.dense_iff.mp hd x (δ/2 / K) (by positivity)
  rw [Metric.mem_ball, dist_comm, dist_eq_norm, lt_div_iff₀ hK] at hxy
  filter_upwards [Metric.tendsto_nhds.mp (hg y hy) (δ/2) (by positivity)] with n hn
  rw [dist_eq_norm] at hn ⊢
  calc
    _ = ‖(F n (x-y) + (F n y-G y)) - G (x-y)‖ := by rw [map_sub, map_sub]; congr 1; abel
    _ ≤ ‖F n (x-y) + (F n y-G y)‖ + ‖G (x-y)‖ := norm_sub_le _ _
    _ ≤ C * ‖x-y‖ + ‖F n y-G y‖ + ‖G‖ * ‖x-y‖ :=
      add_le_add ((norm_add_le _ _).trans (add_le_add ((F n).le_of_opNorm_le (hf n) _) le_rfl))
        (G.le_opNorm _)
    _ < δ := by unfold K at hxy; nlinarith [norm_nonneg (x-y)]
#print axioms denseTimeTests

section Limits

variable [CompleteSpace Y] {B : Y →L[ℝ] Y} {x y : Y} {b : ℝ → Y}


-- claim: P10-t3-1@1
/-- Theorem 3.1, last part of Step 1. Test the temporal derivative
and gain and loss terms separately. Assume enough tests to separate
continuous representatives on the time interval, as well as extraction
and the limiting initial trace. Prove the limiting equation and the
uniqueness argument that removes subsequences. Passing the convolution
to the limit and obtaining the continuous representatives are external. -/
theorem firstTwoScale {G M : Y →L[ℝ] Y} (test : (ℝ → Y) → ℝ)
    (htest : ∀ v w, EqOn v w (Icc 0 T) → test v = test w) {a : ℕ → ℝ}
    {S : Set ((ℝ → Y) →ₗ[ℝ] ℝ)}
    (sep : ∀ v w, ContinuousOn v (Icc 0 T) → ContinuousOn w (Icc 0 T) →
      (∀ q ∈ S, q v = q w) → EqOn v w (Icc 0 T))
    (hcompact : ∀ φ : ℕ → ℕ, Tendsto φ atTop atTop →
      ∃ (ψ : ℕ → ℕ) (v d : ℝ → Y), Tendsto ψ atTop atTop ∧
        v 0 = x ∧ Tendsto (a ∘ φ ∘ ψ) atTop (𝓝 (test v)) ∧
        ContinuousOn d (Icc 0 T) ∧ (∀ t ∈ Icc 0 T, HasDerivWithinAt v (d t) (Icc 0 T) t) ∧
        ∀ q ∈ S, ∃ gain loss : ℕ → ℝ,
          Tendsto (fun n => gain n - loss n) atTop (𝓝 (q d)) ∧
          Tendsto gain atTop (𝓝 (q (G ∘ v))) ∧ Tendsto loss atTop (𝓝 (q (M ∘ v)))) :
    Tendsto a atTop (𝓝 (test (response (G-M) 0 x))) := by
  apply tendsto_of_subseq_tendsto
  intro φ hφ
  obtain ⟨ψ,v,d,_,hx,hv,hc,hd,h⟩ := hcompact φ hφ
  have hcv : ContinuousOn v (Icc 0 T) := fun t ht => (hd t ht).continuousWithinAt
  have he : EqOn d (G ∘ v - M ∘ v) (Icc 0 T) := by
    apply sep _ _ hc ((G.continuous.comp_continuousOn hcv).sub
      (M.continuous.comp_continuousOn hcv))
    intro q hq
    obtain ⟨gain,loss,hg,hl,hm⟩ := h q hq
    rw [map_sub]
    exact tendsto_nhds_unique hg (hl.sub hm)
  have sol : Solves (G-M) 0 x T v := by
    refine ⟨hx, fun t ht => ?_⟩
    change HasDerivWithinAt v ((G ∘ v - M ∘ v) t + 0) _ _
    rw [add_zero, ← he ht]
    exact hd t ht
  rw [← htest _ _ (sol.eq_response continuousOn_const)]
  exact ⟨ψ, hv⟩
#print axioms firstTwoScale

-- claim: P10-t4-9@1
/-- Theorem 4.9, (4.3)–(4.4). Suppose joint two-scale compactness
produces limiting trajectories satisfying the density-weighted equation
and initial traces. Remove the density by a bounded left inverse, derive
the unique position-velocity pair and deduce full convergence of each
chosen scalar test of the displacement. The compactness, two-scale limit
of the force, density inversion and continuous limiting load are inputs. -/
theorem secondTwoScale (ρ Q : Y →L[ℝ] Y) (inv : ∀ y, Q (ρ y) = y)
    (hb : ContinuousOn b (Icc 0 T)) (test : (ℝ → Y) → ℝ)
    (htest : ∀ v w, EqOn v w (Icc 0 T) → test v = test w) {a : ℕ → ℝ}
    (hcompact : ∀ φ : ℕ → ℕ, Tendsto φ atTop atTop →
      ∃ (ψ : ℕ → ℕ) (u v d : ℝ → Y), Tendsto ψ atTop atTop ∧
        u 0 = x ∧ v 0 = y ∧ Tendsto (a ∘ φ ∘ ψ) atTop (𝓝 (test u)) ∧
        ∀ t ∈ Icc 0 T, HasDerivWithinAt u (v t) (Icc 0 T) t ∧
          HasDerivWithinAt v (d t) (Icc 0 T) t ∧ ρ (d t) = B (u t) + b t) :
    ∃ u v, System (Q.comp B) 0 (Q ∘ b) x y T u v ∧
      (∀ w z, System (Q.comp B) 0 (Q ∘ b) x y T w z →
        EqOn w u (Icc 0 T) ∧ EqOn z v (Icc 0 T)) ∧ Tendsto a atTop (𝓝 (test u)) := by
  have hz : ContinuousOn (0 : ℝ → Y) (Icc 0 T) := continuousOn_const
  have hf := Q.continuous.comp_continuousOn hb
  have sol := trajectory_system (Q.comp B) hz hf x y
  refine ⟨_, _, sol, fun _ _ h => h.unique sol hz hf, ?_⟩
  apply tendsto_of_subseq_tendsto
  intro φ hφ
  obtain ⟨ψ,u,v,d,_,hx,hy,hl,h⟩ := hcompact φ hφ
  have j : System (Q.comp B) 0 (Q ∘ b) x y T u v := by
    refine ⟨hx, hy, fun t ht => ?_, fun t ht => ?_⟩
    · simpa only [Pi.zero_apply, add_zero] using (h t ht).1
    · obtain ⟨_,hd,he⟩ := h t ht
      rw [ContinuousLinearMap.comp_apply, Function.comp_apply, ← map_add, ← he, inv]
      exact hd
  rw [← htest _ _ (j.unique sol hz hf).1]
  exact ⟨ψ, hl⟩
#print axioms secondTwoScale

end Limits

end NonLocalLib.Application.P10Limits
