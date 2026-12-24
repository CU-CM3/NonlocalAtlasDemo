module

public import NonLocalLib.Kernel.Variational
public import NonLocalLib.Kernel.Convergence
import Mathlib.Tactic.Positivity

/-!
# Variational limits on changing Hilbert spaces

A path contains the embedding of the terminal energy space into
each path space and the embedding of each path space into a fixed
pivot. Consistency is measured in the moving dual norm. Compactness
is an assumption on all bounded energy sequences, not on solved
sequences. The test identities and the energy bound are derived.
-/

@[expose] public section

noncomputable section

open Filter Set Topology
open scoped RealInnerProductSpace

namespace NonLocalLib.Kernel

open Variational

/-- Data for one prescribed path, with a terminal space V, pivot H
and energy spaces E n. The pivot representation of a terminal test
allows evaluation on a state that need not itself belong to V. -/
structure VariationalPath (H V : Type*) (E : ℕ → Type*)
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [∀ n, NormedAddCommGroup (E n)] [∀ n, InnerProductSpace ℝ (E n)] where
  embed : ∀ n, E n →L[ℝ] H
  includeTest : ∀ n, V →L[ℝ] E n
  terminal : V →L[ℝ] H
  same : ∀ n v, embed n (includeTest n v) = terminal v
  form : ∀ n, E n →L[ℝ] E n →L[ℝ] ℝ
  limitForm : V →L[ℝ] V →L[ℝ] ℝ
  limitCoercive : IsCoercive limitForm
  symmetric : ∀ n u v, form n u v = form n v u
  limitSymmetric : ∀ u v, limitForm u v = limitForm v u
  c : ℝ
  cpos : 0 < c
  coercive : ∀ n u, c * ‖u‖ ^ 2 ≤ form n u u
  C : ℝ
  Cpos : 0 ≤ C
  bounded : ∀ n u v, |form n u v| ≤ C * ‖u‖ * ‖v‖
  M : ℝ
  Mpos : 0 ≤ M
  pivotBound : ∀ n u, ‖embed n u‖ ≤ M * ‖u‖
  N : ℝ
  Npos : 0 ≤ N
  testBound : ∀ n v, ‖includeTest n v‖ ≤ N * ‖v‖
  compact : ∀ u : ∀ n, E n, (∃ R : ℝ, ∀ n, ‖u n‖ ≤ R) →
    CompactAlong (fun n => embed n (u n)) (range terminal)
  tests : Set V
  dense : Dense tests
  consistent : ∀ v ∈ tests, ∃ g : H,
    (∀ w, limitForm v w = ⟪g, terminal w⟫) ∧
    Tendsto (fun n => ‖form n (includeTest n v) - pivotLoad (embed n) g‖) atTop (𝓝 0)

namespace VariationalPath

variable {H V : Type*} {E : ℕ → Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [∀ n, NormedAddCommGroup (E n)] [∀ n, InnerProductSpace ℝ (E n)]
    (P : VariationalPath H V E)

theorem isCoercive (n : ℕ) : IsCoercive (P.form n) :=
  ⟨P.c, P.cpos, fun u => by rw [mul_assoc, ← sq]; exact P.coercive n u⟩

/-- Testing with the state provides the uniform energy estimate
for both continuous and conforming discrete solutions. -/
theorem stability (f : H) {n : ℕ} (u : E n)
    (eq : P.form n u u = ⟪f, P.embed n u⟫) : ‖u‖ ≤ ‖f‖ * P.M / P.c := by
  apply norm_le_div_of_energy u P.cpos (mul_nonneg (norm_nonneg _) P.Mpos)
  apply (P.coercive n u).trans
  rw [eq, mul_assoc]
  exact (real_inner_le_norm _ _).trans
    (mul_le_mul_of_nonneg_left (P.pivotBound n u) (norm_nonneg _))

/-- Consistency against a moving state follows from dual consistency
on the fixed test, symmetry and the uniform energy bound. -/
theorem pass_test (u : ∀ n, E n) {R : ℝ} (bound : ∀ n, ‖u n‖ ≤ R)
    {ψ : ℕ → ℕ} (hψ : Tendsto ψ atTop atTop) {y : V}
    (conv : Tendsto (fun n => P.embed (ψ n) (u (ψ n))) atTop (𝓝 (P.terminal y)))
    {v : V} (hv : v ∈ P.tests) :
    Tendsto (fun n => P.form (ψ n) (u (ψ n)) (P.includeTest (ψ n) v)) atTop
      (𝓝 (P.limitForm y v)) := by
  obtain ⟨g, repr, small⟩ := P.consistent v hv
  let d (n : ℕ) := P.form n (P.includeTest n v) - pivotLoad (P.embed n) g
  have err : Tendsto (fun n => d n (u n)) atTop (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    apply squeeze_zero (fun _ => norm_nonneg _)
      (fun n => ((d n).le_opNorm _).trans
        (mul_le_mul_of_nonneg_left (bound n) (norm_nonneg _)))
    simpa only [d, zero_mul] using small.mul_const R
  have lim := (err.comp hψ).add ((tendsto_const_nhds (x := g)).inner (𝕜 := ℝ) conv)
  rw [zero_add, ← repr, P.limitSymmetric v y] at lim
  apply lim.congr'
  filter_upwards with n
  change P.form (ψ n) (P.includeTest (ψ n) v) (u (ψ n)) - ⟪g, P.embed (ψ n) (u (ψ n))⟫ +
    ⟪g, P.embed (ψ n) (u (ψ n))⟫ = _
  rw [sub_add_cancel, P.symmetric]

variable [CompleteSpace V]

def target (f : H) : V := solve P.limitForm P.limitCoercive (pivotLoad P.terminal f)

/-- Convergence follows as soon as the equations hold asymptotically
on a dense set of fixed tests. No weak equation is assumed of a limit. -/
theorem convergence (f : H) (u : ∀ n, E n)
    (energy : ∀ n, P.form n (u n) (u n) = ⟪f, P.embed n (u n)⟫)
    (equations : ∀ v ∈ P.tests, Tendsto
      (fun n => P.form n (u n) (P.includeTest n v)) atTop (𝓝 ⟪f, P.terminal v⟫)) :
    Tendsto (fun n => P.embed n (u n)) atTop (𝓝 (P.terminal (P.target f))) := by
  have bound (n : ℕ) := P.stability f (u n) (energy n)
  have hc := P.compact u ⟨_, bound⟩
  refine hc.tendsto_of_unique _ (· = P.terminal (P.target f)) ?_ (fun _ _ e => e)
  intro ψ hψ x hx conv
  obtain ⟨y, rfl⟩ := hx
  have tested : EqOn (P.limitForm y) (pivotLoad P.terminal f) P.tests := by
    intro v hv
    exact tendsto_nhds_unique (P.pass_test u bound hψ conv hv) ((equations v hv).comp hψ)
  have all (v : V) : P.limitForm y v = pivotLoad P.terminal f v := by
    apply closure_minimal _ (isClosed_eq (P.limitForm y).continuous
      (pivotLoad P.terminal f).continuous) (P.dense v)
    exact fun _ hv => tested hv
  exact congrArg P.terminal (eq_solve P.limitForm P.limitCoercive (pivotLoad P.terminal f)
    all)

section Exact

variable [∀ n, CompleteSpace (E n)]

def state (f : H) (n : ℕ) : E n :=
  solve (P.form n) (P.isCoercive n) (pivotLoad (P.embed n) f)

omit [CompleteSpace V] in
theorem state_apply (f : H) (n : ℕ) (v : E n) :
    P.form n (P.state f n) v = ⟪f, P.embed n v⟫ :=
  solve_apply _ _ _ _

theorem state_limit (f : H) :
    Tendsto (fun n => P.embed n (P.state f n)) atTop (𝓝 (P.terminal (P.target f))) := by
  apply P.convergence f _ (fun n => P.state_apply f n _)
  intro v _
  simp_rw [P.state_apply, P.same]
  exact tendsto_const_nhds

end Exact

section Discrete

variable (W : ∀ n, Submodule ℝ (E n)) [∀ n, CompleteSpace (W n)]

def trial (f : H) (n : ℕ) : E n :=
  (galerkin (P.form n) (P.isCoercive n) (W n) (pivotLoad (P.embed n) f)).val

omit [CompleteSpace V] in
theorem trial_mem (f : H) (n : ℕ) : P.trial W f n ∈ W n :=
  (galerkin (P.form n) (P.isCoercive n) (W n) (pivotLoad (P.embed n) f)).property

omit [CompleteSpace V] in
theorem trial_apply (f : H) (n : ℕ) (v : E n) (hv : v ∈ W n) :
    P.form n (P.trial W f n) v = ⟪f, P.embed n v⟫ :=
  galerkin_apply _ _ _ _ v hv

/-- Approximants need only be close in the moving energy norm.
They need not lie in the terminal space. -/
def Approximates : Prop :=
  ∀ v ∈ P.tests, ∃ t : ∀ n, E n, (∀ n, t n ∈ W n) ∧
    Tendsto (fun n => ‖P.includeTest n v - t n‖) atTop (𝓝 0)

omit [CompleteSpace V] [∀ n, CompleteSpace (W n)] in
theorem approximates_of_terminal
    (approx : ∀ v ∈ P.tests, ∃ t : ℕ → V, (∀ n, P.includeTest n (t n) ∈ W n) ∧
      Tendsto t atTop (𝓝 v)) : P.Approximates W := by
  intro v hv
  obtain ⟨t, ht, lim⟩ := approx v hv
  refine ⟨fun n => P.includeTest n (t n), ht, ?_⟩
  simp_rw [← map_sub]
  apply squeeze_zero (fun _ => norm_nonneg _) (fun n => P.testBound n (v - t n))
  simpa only [sub_self, norm_zero, mul_zero] using (lim.const_sub v).norm.const_mul P.N

omit [CompleteSpace V] in
theorem trial_stable (f : H) (n : ℕ) : ‖P.trial W f n‖ ≤ ‖f‖ * P.M / P.c :=
  P.stability f _ (P.trial_apply W f n _ (P.trial_mem W f n))

omit [CompleteSpace V] in
theorem trial_tests (f : H) (approx : P.Approximates W) (v : V) (hv : v ∈ P.tests) :
    Tendsto (fun n => P.form n (P.trial W f n) (P.includeTest n v)) atTop
      (𝓝 ⟪f, P.terminal v⟫) := by
  obtain ⟨t, ht, lim⟩ := approx v hv
  let R := ‖f‖ * P.M / P.c
  let d (n : ℕ) := P.form n (P.trial W f n) - pivotLoad (P.embed n) f
  have bound (n : ℕ) (w : E n) : ‖d n w‖ ≤ (P.C * R + ‖f‖ * P.M) * ‖w‖ := by
    change ‖P.form n (P.trial W f n) w - ⟪f, P.embed n w⟫‖ ≤ _
    rw [add_mul, mul_assoc ‖f‖]
    apply (norm_sub_le _ _).trans
    apply add_le_add
    · rw [Real.norm_eq_abs]
      exact (P.bounded n _ w).trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (P.trial_stable W f n) P.Cpos) (norm_nonneg _))
    · exact (norm_inner_le_norm _ _).trans
        (mul_le_mul_of_nonneg_left (P.pivotBound n w) (norm_nonneg _))
  have small : Tendsto (fun n => d n (P.includeTest n v - t n)) atTop (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    apply squeeze_zero (fun _ => norm_nonneg _) (fun n => bound n _)
    simpa only [mul_zero] using lim.const_mul (P.C * R + ‖f‖ * P.M)
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  apply (tendsto_zero_iff_norm_tendsto_zero.mp small).congr'
  filter_upwards with n
  rw [map_sub]
  change ‖P.form n (P.trial W f n) (P.includeTest n v) - ⟪f, P.embed n (P.includeTest n v)⟫ -
    (P.form n (P.trial W f n) (t n) - ⟪f, P.embed n (t n)⟫)‖ = _
  rw [P.same, P.trial_apply W f n _ (ht n), sub_self, sub_zero]

theorem trial_limit (f : H) (approx : P.Approximates W) :
    Tendsto (fun n => P.embed n (P.trial W f n)) atTop (𝓝 (P.terminal (P.target f))) :=
  P.convergence f _ (fun n => P.trial_apply W f n _ (P.trial_mem W f n))
    (P.trial_tests W f approx)

end Discrete

end VariationalPath
end NonLocalLib.Kernel
