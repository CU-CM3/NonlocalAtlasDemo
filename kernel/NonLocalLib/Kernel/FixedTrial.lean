module

public import NonLocalLib.Kernel.VariationalPath
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Varying energy spaces and a fixed discretization scale

A bounded family of trial states has no unwanted pivot limits if
limits lying in the terminal energy space always belong to the terminal
trial space. One sufficient condition uses approximation by every fixed
closed image. The starting index may depend on the image.
-/

@[expose] public section

noncomputable section

open Filter Set Topology Metric
open scoped RealInnerProductSpace

namespace NonLocalLib.Kernel.VariationalPath

open Variational

variable {H V : Type*} {E : ℕ → Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [∀ n, NormedAddCommGroup (E n)] [∀ n, InnerProductSpace ℝ (E n)]
    (P : VariationalPath H V E) (W : ∀ n, Submodule ℝ (E n)) (U : Submodule ℝ V)

/-- Sequential membership is required only on paths bounded in energy. -/
def ClosedLimit : Prop :=
  ∀ ψ : ℕ → ℕ, Tendsto ψ atTop atTop → ∀ a : ∀ n, E (ψ n),
    (∀ n, a n ∈ W (ψ n)) → (∃ R : ℝ, ∀ n, ‖a n‖ ≤ R) →
    ∀ y : V, Tendsto (fun n => P.embed (ψ n) (a n)) atTop (𝓝 (P.terminal y)) → y ∈ U

theorem closedLimit_of_distance {I : Type*} (K : I → Set H)
    (closed : ∀ i, IsClosed (K i)) (nonempty : ∀ i, (K i).Nonempty)
    (intersection : ∀ y, (∀ i, P.terminal y ∈ K i) → y ∈ U)
    (approx : ∀ ψ : ℕ → ℕ, Tendsto ψ atTop atTop → ∀ a : ∀ n, E (ψ n),
      (∀ n, a n ∈ W (ψ n)) → (∃ R : ℝ, ∀ n, ‖a n‖ ≤ R) →
      ∀ i, Tendsto (fun n => infDist (P.embed (ψ n) (a n)) (K i)) atTop (𝓝 0)) :
    P.ClosedLimit W U := by
  intro ψ hψ a ha bound y lim
  apply intersection
  intro i
  apply ((closed i).mem_iff_infDist_zero (nonempty i)).mpr
  exact tendsto_nhds_unique (((continuous_infDist_pt (K i)).tendsto _).comp lim)
    (approx ψ hψ a ha bound i)

theorem closedLimit_of_eventual {I : Type*} (K : I → Set H)
    (closed : ∀ i, IsClosed (K i))
    (intersection : ∀ y, (∀ i, P.terminal y ∈ K i) → y ∈ U)
    (eventual : ∀ i, ∀ᶠ n in atTop, ∀ v ∈ W n, P.embed n v ∈ K i) :
    P.ClosedLimit W U := by
  intro ψ hψ a ha _ y lim
  apply intersection
  intro i
  apply (closed i).mem_of_tendsto lim
  exact (hψ.eventually (eventual i)).mono fun n hn => hn _ (ha n)

/-- Strengthened continuity for uniformly bounded perturbations with
vanishing pivot norm. Only the terminal trial tests are needed. -/
def Vanishes : Prop :=
  ∀ ψ : ℕ → ℕ, Tendsto ψ atTop atTop → ∀ d : ∀ n, E (ψ n),
    (∀ n, d n ∈ W (ψ n)) → (∃ R : ℝ, ∀ n, ‖d n‖ ≤ R) →
    Tendsto (fun n => P.embed (ψ n) (d n)) atTop (𝓝 0) →
    ∀ v ∈ U, Tendsto (fun n => P.form (ψ n) (d n) (P.includeTest (ψ n) v)) atTop (𝓝 0)

variable [∀ n, CompleteSpace (W n)] [CompleteSpace U]

def terminalTrial (f : H) : V :=
  (galerkin P.limitForm P.limitCoercive U (pivotLoad P.terminal f)).val

omit [∀ n, CompleteSpace (W n)] in
theorem terminalTrial_unique (f : H) {y : V} (hy : y ∈ U)
    (eq : ∀ v ∈ U, P.limitForm y v = ⟪f, P.terminal v⟫) : y = P.terminalTrial U f := by
  have a : (⟨y, hy⟩ : U) = galerkin P.limitForm P.limitCoercive U (pivotLoad P.terminal f) :=
    eq_solve _ (coerciveOn P.limitForm P.limitCoercive U)
      ((pivotLoad P.terminal f).comp U.subtypeL) (fun v => eq v v.property)
  exact congrArg Subtype.val a

theorem fixed (f : H) (common : ∀ v ∈ U, ∀ n, P.includeTest n v ∈ W n)
    (admissible : P.ClosedLimit W U)
    (forms : ∀ u ∈ U, ∀ v ∈ U, Tendsto
      (fun n => P.form n (P.includeTest n u) (P.includeTest n v))
      atTop (𝓝 (P.limitForm u v)))
    (vanish : P.Vanishes W U) :
    Tendsto (fun n => P.embed n (P.trial W f n)) atTop (𝓝 (P.terminal (P.terminalTrial U f))) := by
  have bounded := P.trial_stable W f
  have hc := P.compact _ ⟨_, bounded⟩
  refine hc.tendsto_of_unique _ (· = P.terminal (P.terminalTrial U f)) ?_ (fun _ _ e => e)
  intro ψ hψ x hx lim
  obtain ⟨y, rfl⟩ := hx
  have mem (n : ℕ) := P.trial_mem W f (ψ n)
  have hy := admissible ψ hψ _ mem ⟨_, fun n => bounded (ψ n)⟩ y lim
  apply congrArg P.terminal
  apply P.terminalTrial_unique U f hy
  intro v hv
  let d (n : ℕ) := P.trial W f (ψ n) - P.includeTest (ψ n) y
  have hd (n : ℕ) : d n ∈ W (ψ n) := (W _).sub_mem (mem n) (common y hy (ψ n))
  have bd (n : ℕ) : ‖d n‖ ≤ ‖f‖ * P.M / P.c + P.N * ‖y‖ :=
    (norm_sub_le _ _).trans (add_le_add (bounded (ψ n)) (P.testBound (ψ n) y))
  have small : Tendsto (fun n => P.embed (ψ n) (d n)) atTop (𝓝 0) := by
    simp only [d, map_sub, P.same]
    simpa only [Function.comp_apply, sub_self] using lim.sub_const (P.terminal y)
  have pair := (vanish ψ hψ d hd ⟨_, bd⟩ small v hv).add ((forms y hy v hv).comp hψ)
  rw [zero_add] at pair
  have final : Tendsto (fun _ : ℕ => ⟪f, P.terminal v⟫) atTop (𝓝 (P.limitForm y v)) := by
    apply pair.congr'
    filter_upwards with n
    simp only [Function.comp_apply, d, map_sub]
    change P.form (ψ n) (P.trial W f (ψ n)) (P.includeTest (ψ n) v) -
      P.form (ψ n) (P.includeTest (ψ n) y) (P.includeTest (ψ n) v) +
      P.form (ψ n) (P.includeTest (ψ n) y) (P.includeTest (ψ n) v) = _
    rw [sub_add_cancel, P.trial_apply W f (ψ n) _ (common v hv _), P.same]
  exact tendsto_nhds_unique final tendsto_const_nhds

end NonLocalLib.Kernel.VariationalPath
