module

public import NonLocalLib.Application.N2Parameters
public import NonLocalLib.Kernel.WeakClosure

/-!
# N2 · Fixed mesh and varying model

A set intersection guarantees access to common test vectors. Admissibility
of limits is separate. It follows for a fixed closed ambient trial space.
For this argument, test consistency on a dense set suffices for both
bilinear-form limits, by boundedness of the induced functionals.
-/

@[expose] public section

noncomputable section

open Filter Set Topology NonLocalLib.Kernel NonLocalLib.Kernel.Variational
open scoped RealInnerProductSpace

namespace NonLocalLib.Application.N2

variable {I H V : Type*} {E : I → Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [∀ i, NormedAddCommGroup (E i)] [∀ i, InnerProductSpace ℝ (E i)]

namespace Family

variable {L : Filter I} (F : Family L H V E)

/-- Pass a varying sequence of states against any terminal test by
extending convergence on the common dense test space. -/
theorem passage {k : ℕ → I} (hk : Tendsto k atTop L) {u : ∀ n, E (k n)}
    (bounded : ∃ R : ℝ, ∀ n, ‖u n‖ ≤ R) {y : V}
    (limit : Tendsto (fun n => F.embed (k n) (u n)) atTop (𝓝 (F.terminal y))) (v : V) :
    Tendsto (fun n => F.form (k n) (u n) (F.inc (k n) v)) atTop (𝓝 (F.localForm y v)) := by
  obtain ⟨R, hR⟩ := bounded
  have r : 0 ≤ R := (norm_nonneg _).trans (hR 0)
  let a (n : ℕ) : StrongDual ℝ V := (F.form (k n) (u n)).comp (F.inc (k n))
  have bd : ∀ᶠ n in atTop, ‖a n‖ ≤ F.C * R * F.N := by
    filter_upwards with n
    apply ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg (mul_nonneg F.Cpos r) F.Npos)
    intro z
    rw [mul_assoc, Real.norm_eq_abs]
    exact (F.bounded _ _ _).trans (mul_le_mul
      (mul_le_mul_of_nonneg_left (hR n) F.Cpos) (F.testBound _ _)
      (norm_nonneg _) (mul_nonneg F.Cpos r))
  have all := WeakClosure.denseTests a (F.localForm y) (mul_nonneg (mul_nonneg F.Cpos r) F.Npos)
    bd F.dense (fun _ hv => (F.along k hk).pass_test u hR tendsto_id limit hv)
  exact WeakDual.tendsto_iff_forall_eval_tendsto.mp all v

#print axioms passage

/-- The extra condition on a fixed family of trial spaces. -/
def Admissible (W : ∀ i, Submodule ℝ (E i)) (U : Submodule ℝ V) : Prop :=
  ∀ k : ℕ → I, Tendsto k atTop L → ∀ u : ∀ n, E (k n), (∀ n, u n ∈ W (k n)) →
    (∃ R : ℝ, ∀ n, ‖u n‖ ≤ R) →
    ∀ y : V, Tendsto (fun n => F.embed (k n) (u n)) atTop (𝓝 (F.terminal y)) → y ∈ U

def limitDiscrete (U : Submodule ℝ V) [CompleteSpace U] (f : H) : V :=
  (galerkin F.localForm F.localCoercive U (pivotLoad F.terminal f)).val

variable [L.IsCountablyGenerated]

-- claim: N2-theorem-2-7@2
/-- Fixed-mesh convergence under the added sequential trial-limit
condition. Only the common-test direction of the intersection is used.
The two continuity conditions (2.12) and (2.13) follow from the dense
consistency and uniform bounds, including on every subsequence. -/
theorem fixedLimit (W : ∀ i, Submodule ℝ (E i)) (U : Submodule ℝ V)
    [∀ i, CompleteSpace (W i)] [CompleteSpace U] (f : H)
    (common : ∀ v ∈ U, ∀ i, F.inc i v ∈ W i) (admissible : F.Admissible W U) :
    Tendsto (fun i => ‖F.embed i (F.discrete W f i) - F.terminal (F.limitDiscrete U f)‖)
      L (𝓝 0) := by
  refine tendsto_iff_norm_sub_tendsto_zero.mp ?_
  apply tendsto_iff_seq_tendsto.mpr
  intro k hk
  let P := F.along k hk
  let T := fun n => W (k n)
  have closed : P.ClosedLimit T U := fun ψ hψ => admissible _ (hk.comp hψ)
  have vanish : P.Vanishes T U := by
    intro ψ hψ d _ bound lim v _
    have h := F.passage (k := k ∘ ψ) (hk.comp hψ) (u := d) bound (y := 0)
      (by rw [map_zero]; exact lim) v
    rw [map_zero] at h
    exact h
  refine P.fixed T U f (fun v hv n => common v hv (k n)) closed ?_ vanish
  intro u _ v _
  exact F.passage hk (u := fun n => F.inc (k n) u)
    ⟨F.N * ‖u‖, fun n => F.testBound (k n) u⟩ (y := u)
    (by simp only [F.same]; exact tendsto_const_nhds) v

#print axioms fixedLimit

-- claim: N2-theorem-3-12@2
/-- Fixed ambient trial space as in the Atlas revision of Theorem 3.12.
The spaces are inverse images of a closed pivot space, so compactness
limits stay in it. A fixed finite-dimensional space works even if its
vectors have jumps. Verifying the energy-family assumptions for the
volume-constrained diffusion problem is a separate step. -/
theorem ambientLimit (D : Submodule ℝ H) (hD : IsClosed (D : Set H))
    [∀ i, CompleteSpace (D.comap (F.embed i).toLinearMap)]
    [CompleteSpace (D.comap F.terminal.toLinearMap)] (f : H) :
    Tendsto (fun i => ‖F.embed i
      (F.discrete (fun j => D.comap (F.embed j).toLinearMap) f i) -
      F.terminal (F.limitDiscrete (D.comap F.terminal.toLinearMap) f)‖) L (𝓝 0) := by
  apply F.fixedLimit
  · intro v hv i
    change F.embed i (F.inc i v) ∈ D
    rw [F.same]
    exact hv
  · intro k _ u hu _ y hy
    exact hD.mem_of_tendsto hy (Eventually.of_forall hu)

#print axioms ambientLimit

end Family

end NonLocalLib.Application.N2
