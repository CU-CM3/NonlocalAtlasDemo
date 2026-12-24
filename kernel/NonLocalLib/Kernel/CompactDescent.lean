module

public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Topology.Order.MonotoneConvergence
public import Mathlib.Analysis.Real.Sqrt

/-!
# Descent on a compact invariant set

The observable can converge even if the fixed points of the update are
not unique. Only a subsequence is extracted in the larger state space.
-/

public section
namespace NonLocalLib.Kernel.CompactDescent
open Set Filter Topology

variable {X : Type*} [TopologicalSpace X] [FirstCountableTopology X]
    {K : Set X} {T : X → X} {F : X → ℝ} {p : ℕ → X}

omit [TopologicalSpace X] [FirstCountableTopology X] in
theorem in_set (inv : MapsTo T K K) (init : p 0 ∈ K) (iter : ∀ n, p (n+1) = T (p n))
    (n : ℕ) : p n ∈ K := by
  induction n with
  | zero => exact init
  | succ n ih => rw [iter]; exact inv ih

theorem stationary (compact : IsCompact K) (inv : MapsTo T K K)
    (ct : Continuous T) (cf : Continuous F) (pos : ∀ x ∈ K, 0 ≤ F x)
    (strict : ∀ x ∈ K, T x ≠ x → F (T x) < F x)
    (init : p 0 ∈ K) (iter : ∀ n, p (n+1) = T (p n)) :
    ∃ x ∈ K, T x = x ∧ Tendsto (fun n => F (p n)) atTop (𝓝 (F x)) := by
  have hp := in_set inv init iter
  have dec : Antitone (fun n => F (p n)) := by
    apply antitone_nat_of_succ_le
    intro n
    rw [iter]
    by_cases h : T (p n) = p n
    · rw [h]
    · exact (strict _ (hp n) h).le
  have hb : BddBelow (range (fun n => F (p n))) := by
    refine ⟨0, ?_⟩
    rintro _ ⟨n, rfl⟩
    exact pos _ (hp n)
  have h := tendsto_atTop_ciInf dec hb
  obtain ⟨x, hx, φ, mono, hs⟩ := compact.tendsto_subseq hp
  have he := tendsto_nhds_unique (h.comp mono.tendsto_atTop)
    (cf.continuousAt.tendsto.comp hs)
  have hφ : StrictMono (fun n => φ n + 1) := fun _ _ h => Nat.add_lt_add_right (mono h) _
  have lim := h.comp hφ.tendsto_atTop
  have hl : Tendsto (fun n => F (p (φ n + 1))) atTop (𝓝 (F (T x))) := by
    simp_rw [iter]
    exact ((cf.comp ct).continuousAt.tendsto.comp hs)
  have he' := tendsto_nhds_unique lim hl
  refine ⟨x, hx, ?_, by rwa [← he]⟩
  by_contra ne
  exact (strict _ hx ne).ne (he'.symm.trans he)

omit [TopologicalSpace X] [FirstCountableTopology X] in
theorem observable {E : Type*} [NormedAddCommGroup E] {D : X → E} {x : X}
    (hp : ∀ n, p n ∈ K)
    (minimizes : ∀ y ∈ K, ‖D y - D x‖ ^ 2 ≤ F y - F x)
    (lim : Tendsto (fun n => F (p n)) atTop (𝓝 (F x))) :
    Tendsto (fun n => D (p n)) atTop (𝓝 (D x)) := by
  have l : Tendsto (fun n => F (p n) - F x) atTop (𝓝 0) := by
    simpa only [sub_self] using lim.sub_const (F x)
  have h : Tendsto (fun n => ‖D (p n) - D x‖ ^ 2) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds l
      (fun _ => sq_nonneg _) (fun n => minimizes _ (hp n))
  rw [tendsto_iff_norm_sub_tendsto_zero]
  simpa only [Function.comp_def, Real.sqrt_sq (norm_nonneg _), Real.sqrt_zero] using
    (Real.continuous_sqrt.tendsto _).comp h

end NonLocalLib.Kernel.CompactDescent
