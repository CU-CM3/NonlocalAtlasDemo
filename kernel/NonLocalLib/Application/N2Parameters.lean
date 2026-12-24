module

public import NonLocalLib.Kernel.FixedTrial

/-!
# N2 · From energy-space hypotheses to the parameter limit

A single family is fixed before any parameter or mesh sequence is chosen.
Take L to be atTop on the nonnegative model parameters. A filter on the
horizons tending to zero works as well. The constants do not depend on
the sequence, the load, or a limit point.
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

/-- Assumptions 2.1–2.3 in the directions used by the argument. The
compactness property is stated for all uniformly bounded sequences
in the moving spaces. No compactness of the Galerkin solutions or
convergence of their weak equations is separately required. -/
structure Family (L : Filter I) (H V : Type*) (E : I → Type*)
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [∀ i, NormedAddCommGroup (E i)] [∀ i, InnerProductSpace ℝ (E i)] where
  embed : ∀ i, E i →L[ℝ] H
  inc : ∀ i, V →L[ℝ] E i
  terminal : V →L[ℝ] H
  same : ∀ i v, embed i (inc i v) = terminal v
  form : ∀ i, E i →L[ℝ] E i →L[ℝ] ℝ
  localForm : V →L[ℝ] V →L[ℝ] ℝ
  localCoercive : IsCoercive localForm
  symmetric : ∀ i u v, form i u v = form i v u
  localSymmetric : ∀ u v, localForm u v = localForm v u
  c : ℝ
  cpos : 0 < c
  coercive : ∀ i u, c * ‖u‖ ^ 2 ≤ form i u u
  C : ℝ
  Cpos : 0 ≤ C
  bounded : ∀ i u v, |form i u v| ≤ C * ‖u‖ * ‖v‖
  M : ℝ
  Mpos : 0 ≤ M
  pivotBound : ∀ i u, ‖embed i u‖ ≤ M * ‖u‖
  N : ℝ
  Npos : 0 ≤ N
  testBound : ∀ i v, ‖inc i v‖ ≤ N * ‖v‖
  compact : ∀ k : ℕ → I, Tendsto k atTop L →
    ∀ u : ∀ n, E (k n), (∃ R : ℝ, ∀ n, ‖u n‖ ≤ R) →
    CompactAlong (fun n => embed (k n) (u n)) (range terminal)
  tests : Set V
  dense : Dense tests
  consistent : ∀ v ∈ tests, ∃ g : H,
    (∀ w, localForm v w = ⟪g, terminal w⟫) ∧
    Tendsto (fun i => ‖form i (inc i v) - pivotLoad (embed i) g‖) L (𝓝 0)

namespace Family

variable {L : Filter I} (F : Family L H V E)

def along (k : ℕ → I) (hk : Tendsto k atTop L) :
    VariationalPath H V (fun n => E (k n)) where
  embed n := F.embed (k n)
  includeTest n := F.inc (k n)
  terminal := F.terminal
  same n := F.same (k n)
  form n := F.form (k n)
  limitForm := F.localForm
  limitCoercive := F.localCoercive
  symmetric n := F.symmetric (k n)
  limitSymmetric := F.localSymmetric
  c := F.c
  cpos := F.cpos
  coercive n := F.coercive (k n)
  C := F.C
  Cpos := F.Cpos
  bounded n := F.bounded (k n)
  M := F.M
  Mpos := F.Mpos
  pivotBound n := F.pivotBound (k n)
  N := F.N
  Npos := F.Npos
  testBound n := F.testBound (k n)
  compact := F.compact k hk
  tests := F.tests
  dense := F.dense
  consistent v hv := by
    obtain ⟨g, repr, lim⟩ := F.consistent v hv
    exact ⟨g, repr, lim.comp hk⟩

theorem coerciveAt (i : I) : IsCoercive (F.form i) :=
  ⟨F.c, F.cpos, fun u => by rw [mul_assoc, ← sq]; exact F.coercive i u⟩

def solution [∀ i, CompleteSpace (E i)] (f : H) (i : I) : E i :=
  solve (F.form i) (F.coerciveAt i) (pivotLoad (F.embed i) f)

def target [CompleteSpace V] (f : H) : V :=
  solve F.localForm F.localCoercive (pivotLoad F.terminal f)

def discrete (W : ∀ i, Submodule ℝ (E i)) [∀ i, CompleteSpace (W i)]
    (f : H) (i : I) : E i :=
  (galerkin (F.form i) (F.coerciveAt i) (W i) (pivotLoad (F.embed i) f)).val

-- claim: N2-theorem-2-5@2
/-- Atlas revision of Theorem 2.5. Solve both variational equations for the same pivot
load. Compactness, coercivity and moving dual consistency yield the
strong limit over the whole parameter filter, including real parameters
tending to infinity. -/
theorem parameterLimit [L.IsCountablyGenerated] [CompleteSpace V]
    [∀ i, CompleteSpace (E i)] (f : H) :
    (∀ i v, F.form i (F.solution f i) v = ⟪f, F.embed i v⟫) ∧
    (∀ v, F.localForm (F.target f) v = ⟪f, F.terminal v⟫) ∧
    Tendsto (fun i => ‖F.embed i (F.solution f i) - F.terminal (F.target f)‖) L (𝓝 0) := by
  have h : Tendsto (fun i => F.embed i (F.solution f i)) L (𝓝 (F.terminal (F.target f))) :=
    tendsto_iff_seq_tendsto.mpr fun k hk => (F.along k hk).state_limit f
  exact ⟨fun i => solve_apply _ (F.coerciveAt i) (pivotLoad (F.embed i) f),
    solve_apply _ F.localCoercive (pivotLoad F.terminal f), tendsto_iff_norm_sub_tendsto_zero.mp h⟩

#print axioms parameterLimit

-- claim: N2-theorem-2-9@2
/-- Atlas revision of Theorem 2.9. Before taking the joint limit fix all spaces indexed by
the parameter and the mesh. Under (2.6) on each prescribed joint path,
the Galerkin solutions converge for every pair of sequences. There is
no mesh-to-horizon coupling. -/
theorem jointPaths [CompleteSpace V] {J : Type*} (D : Filter J)
    (W : ∀ i, J → Submodule ℝ (E i)) [∀ i j, CompleteSpace (W i j)] (f : H)
    (approx : ∀ k : ℕ → I, Tendsto k atTop L → ∀ m : ℕ → J, Tendsto m atTop D →
      ∀ v ∈ F.tests, ∃ t : ℕ → V, (∀ n, F.inc (k n) (t n) ∈ W (k n) (m n)) ∧
        Tendsto t atTop (𝓝 v)) :
    ∀ k : ℕ → I, Tendsto k atTop L → ∀ m : ℕ → J, Tendsto m atTop D →
      Tendsto (fun n => ‖F.embed (k n) (F.discrete (fun i => W i (m n)) f (k n)) -
        F.terminal (F.target f)‖) atTop (𝓝 0) := by
  intro k hk m hm
  let P := F.along k hk
  let U := fun n => W (k n) (m n)
  exact tendsto_iff_norm_sub_tendsto_zero.mp
    (P.trial_limit U f (P.approximates_of_terminal U (approx k hk m hm)))

#print axioms jointPaths

end Family

end NonLocalLib.Application.N2
