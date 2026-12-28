module

public import NonLocalLib.Kernel.TestedSlopes
import Mathlib.Tactic.Linarith

/-!
# Recovering every time from a dense class of spatial tests
-/

@[expose] public section
noncomputable section

namespace NonLocalLib.Kernel.Trajectory
open Filter Set Topology MeasureTheory
open scoped RealInnerProductSpace

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {ρ T C t : ℝ} {b u : ℝ → H} {p : ℕ → H → ℝ}
    {x w a g : ℕ → ℝ → H} {S : Set H}

/-- A bound on the acceleration against each test, uniform in the approximation
index and time. A bound on the full norm of the acceleration is not needed. -/
def TestedBound (T : ℝ) (a : ℕ → ℝ → H) (S : Set H) : Prop :=
  ∀ q ∈ S, ∃ K : ℝ, 0 ≤ K ∧ ∀ n, ∀ s ∈ Icc 0 T, ‖⟪a n s,q⟫‖ ≤ K

theorem testedDerivative
    (hm : ∀ n, Motion ρ T b (p n) (x n) (w n) (a n) (g n))
    (ha : TestedBound T a S)
    (hx : ∀ s ∈ Icc 0 T, Tendsto (fun n => x n s) atTop (𝓝 (u s)))
    (ht : t ∈ Icc 0 T) {v : H} {φ : ℕ → ℕ} (hf : Tendsto φ atTop atTop)
    (hv : ∀ y : H, Tendsto (fun n => ⟪w (φ n) t,y⟫) atTop (𝓝 ⟪v,y⟫))
    {q : H} (hq : q ∈ S) :
    HasDerivWithinAt (fun r => ⟪u r,q⟫) ⟪v,q⟫ (Icc 0 T) t := by
  obtain ⟨K,hk,e⟩ := ha q hq
  apply slopeLimit (f := fun n s => ⟪x (φ n) s,q⟫) (g := fun n s => ⟪w (φ n) s,q⟫)
    (h := fun n s => ⟪a (φ n) s,q⟫) hk _ _ (fun n => e _) _ ht (hv q)
  · intro n r hr
    simpa using ((hm (φ n)).velocity r hr).inner ℝ (hasDerivWithinAt_const r (Icc 0 T) q)
  · intro n r hr
    simpa using ((hm (φ n)).acceleration r hr).inner ℝ (hasDerivWithinAt_const r (Icc 0 T) q)
  · exact fun r hr => ((hx r hr).comp hf).inner (𝕜 := ℝ) tendsto_const_nhds

theorem denseTestUnique (hT : 0 < T) (ht : t ∈ Icc 0 T) (hs : Dense S)
    {v y : H}
    (hv : ∀ q ∈ S, HasDerivWithinAt (fun r => ⟪u r,q⟫) ⟪v,q⟫ (Icc 0 T) t)
    (hy : ∀ q ∈ S, HasDerivWithinAt (fun r => ⟪u r,q⟫) ⟪y,q⟫ (Icc 0 T) t) :
    v = y := by
  have sub : S ⊆ {q | ⟪v,q⟫ = ⟪y,q⟫} := by
    intro q hq
    have h := uniqueDiffOn_Icc hT t ht
    exact ((hv q hq).derivWithin h).symm.trans ((hy q hq).derivWithin h)
  have cl : IsClosed {q | ⟪v,q⟫ = ⟪y,q⟫} :=
    isClosed_eq (continuous_const.inner continuous_id) (continuous_const.inner continuous_id)
  have h : ⟪v,v-y⟫ = ⟪y,v-y⟫ := closure_minimal sub cl (hs (v-y))
  exact sub_eq_zero.mp (inner_self_eq_zero (𝕜 := ℝ) |>.mp (by rw [inner_sub_left,h,sub_self]))

variable [CompleteSpace H] [TopologicalSpace.SeparableSpace H]

/-- For a convergent sequence of displacements the velocities converge weakly
at *each* time. Subsequences are only used to identify the possible limits. -/
theorem pointwiseVelocity (hT : 0 < T) (ht : t ∈ Icc 0 T)
    (hm : ∀ n, Motion ρ T b (p n) (x n) (w n) (a n) (g n))
    (hs : Dense S) (ha : TestedBound T a S)
    (hx : ∀ s ∈ Icc 0 T, Tendsto (fun n => x n s) atTop (𝓝 (u s)))
    (bd : ∀ n, ‖w n t‖ ≤ C) :
    ∃ v : H, ‖v‖ ≤ C ∧
      (∀ q ∈ S, HasDerivWithinAt (fun r => ⟪u r,q⟫) ⟪v,q⟫ (Icc 0 T) t) ∧
      ∀ y : H, Tendsto (fun n => ⟪w n t,y⟫) atTop (𝓝 ⟪v,y⟫) := by
  obtain ⟨v,φ,mφ,hv,h⟩ := weak_subsequence _ bd
  have d := fun q (hq : q ∈ S) => testedDerivative hm ha hx ht mφ.tendsto_atTop h hq
  refine ⟨v,hv,d,fun y => ?_⟩
  rw [Metric.tendsto_nhds]
  intro ε he
  by_contra bad
  obtain ⟨ψ,mψ,far⟩ := extraction_of_frequently_atTop (not_eventually.mp bad)
  obtain ⟨z,χ,mχ,_,hz⟩ := weak_subsequence (fun n => w (ψ n) t) (fun n => bd _)
  have eq : v = z := denseTestUnique hT ht hs d fun q hq =>
    testedDerivative hm ha hx ht (φ := ψ ∘ χ) (mψ.comp mχ).tendsto_atTop hz hq
  subst z
  obtain ⟨n,hn⟩ := (Metric.tendsto_nhds.mp (hz y) ε he).exists
  exact far (χ n) hn

#print axioms testedDerivative
#print axioms denseTestUnique
#print axioms pointwiseVelocity
end NonLocalLib.Kernel.Trajectory
