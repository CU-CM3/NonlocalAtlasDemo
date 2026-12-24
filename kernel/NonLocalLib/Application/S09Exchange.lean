module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Linarith

/-!
# S09 · coarse parameter search for the explicit coupling

Group the two nonlocal rows in the invertible first block of
(4.7). The local interior row and the interface trace stay
separate. Old local data feed the Robin condition, but only
the new nonlocal trace feeds the Dirichlet condition.
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.S09.Exchange

variable {I J L G : Type*}
  [AddCommGroup I] [AddCommGroup J] [AddCommGroup L] [AddCommGroup G]
  [Module ℂ I] [Module ℂ J] [Module ℂ L] [Module ℂ G]

abbrev State (I J L G : Type*) := (I × J) × (L × G)

/-- M blocks absorb the time step. The nonlocal block includes
the Robin diagonal, and T₁,T₂ include the left factor Σ₁. -/
structure Blocks (I J L G : Type*) [AddCommGroup I] [AddCommGroup J]
    [AddCommGroup L] [AddCommGroup G] [Module ℂ I] [Module ℂ J] [Module ℂ L] [Module ℂ G] where
  nonlocalBlock : (I × J) ≃ₗ[ℂ] (I × J)
  localBlock : L ≃ₗ[ℂ] L
  M₁ : I →ₗ[ℂ] I
  M₂ : J →ₗ[ℂ] J
  M₃ : L →ₗ[ℂ] L
  T₁ : L →ₗ[ℂ] J
  T₂ : G →ₗ[ℂ] J
  transfer : J →ₗ[ℂ] G
  B₁₂ : G →ₗ[ℂ] L

variable (S : Blocks I J L G)

def nonlocalData (u : State I J L G) :=
  (S.M₁ u.1.1, S.M₂ u.1.2 + S.T₁ u.2.1 + S.T₂ u.2.2)

def amplification (u : State I J L G) : State I J L G :=
  let v := S.nonlocalBlock.symm (nonlocalData S u)
  let g := S.transfer v.2
  (v, S.localBlock.symm (S.M₃ u.2.1 - S.B₁₂ g), g)

def rows (u v : State I J L G) : Prop :=
  S.nonlocalBlock v.1 = nonlocalData S u ∧
  S.localBlock v.2.1 + S.B₁₂ v.2.2 = S.M₃ u.2.1 ∧
  v.2.2 = S.transfer v.1.2

-- claim: S09-result-2@1
/-- The four rows of the homogeneous exchange (4.7) have a
unique solution obtained by the sequential Robin solve, Dirichlet
transfer and local interior solve. The two leading blocks must be
invertible. No fine-grid error estimate is inferred. -/
theorem exactly_sequential (u v : State I J L G) :
    rows S u v ↔ v = amplification S u := by
  constructor
  · rintro ⟨hN,hL,hG⟩
    have n := S.nonlocalBlock.eq_symm_apply.mpr hN
    have g := hG.trans (congrArg (fun y => S.transfer y.2) n)
    rw [g] at hL
    have l := S.localBlock.eq_symm_apply.mpr (eq_sub_of_add_eq hL)
    exact Prod.ext n (Prod.ext l g)
  · rintro rfl
    simp [rows,amplification]

variable {ι : Type*} [Fintype ι] [Nonempty ι]

def radius (z : ι → ℂ) : ℝ := Finset.univ.sup' Finset.univ_nonempty fun i => ‖z i‖

theorem below (z : ι → ℂ) (i : ι) : ‖z i‖ ≤ radius z :=
  Finset.le_sup' (fun i => ‖z i‖) (Finset.mem_univ i)

omit [Fintype ι] [Nonempty ι] in
theorem mode_iterate (coords : State I J L G ≃ₗ[ℂ] (ι → ℂ)) (z : ι → ℂ)
    (action : ∀ u i, coords (amplification S u) i = z i * coords u i)
    (u : ℕ → State I J L G) (hu : ∀ n, rows S (u n) (u (n+1))) (n : ℕ) (i : ι) :
    coords (u n) i = z i ^ n * coords (u 0) i := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [(exactly_sequential S _ _).mp (hu n),action, ih,pow_succ',mul_assoc]

-- claim: S09-result-2@1
/-- On a finite list of coarse Robin coefficients, the minimax
search (4.8) attains its minimum. With a diagonalization for
the selected method the minimum bounds every modal amplification,
including under iteration. A defective matrix need not satisfy
this estimate in such coordinates. -/
theorem coarse_choice (D : ℝ → Blocks I J L G) (z : ℝ → ι → ℂ)
    (grid : Finset ℝ) (h : grid.Nonempty) (pos : ∀ b ∈ grid, 0 ≤ b) :
    ∃ b ∈ grid, 0 ≤ b ∧ (∀ a ∈ grid, radius (z b) ≤ radius (z a)) ∧
    ∀ e : State I J L G ≃ₗ[ℂ] (ι → ℂ),
    (∀ u i, e (amplification (D b) u) i = z b i * e u i) →
    ∀ u : ℕ → State I J L G, (∀ n, rows (D b) (u n) (u (n+1))) →
    ∀ n i, ‖e (u n) i‖ ≤ radius (z b)^n * ‖e (u 0) i‖ := by
  obtain ⟨b,hb,hm⟩ := Finset.exists_min_image grid (fun a => radius (z a)) h
  refine ⟨b,hb,pos b hb,hm,?_⟩
  intro e act u hu n i
  rw [mode_iterate (D b) e (z b) act u hu n i, norm_mul,norm_pow]
  exact mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (norm_nonneg _) (below (z b) i) n) (norm_nonneg _)

#print axioms exactly_sequential
#print axioms coarse_choice
end NonLocalLib.Application.S09.Exchange
