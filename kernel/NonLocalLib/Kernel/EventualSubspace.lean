module

public import Mathlib.RingTheory.Noetherian.Basic
public import Mathlib.LinearAlgebra.FiniteDimensional.Basic
public import Mathlib.MeasureTheory.Measure.Basic

/-!
# Uniform index for eventual linear identities

A finite-dimensional random vector cannot almost surely lie eventually
in a sequence of subspaces unless an entire tail contains it almost surely.
No measurability of the chosen index is needed.
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Kernel.EventualSubspace

open MeasureTheory Set Filter Topology
open scoped ENNReal

variable {Ω E : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [AddCommGroup E] [Module ℝ E] [FiniteDimensional ℝ E]

theorem common {Y : Ω → E} {L : ℕ → E →ₗ[ℝ] ℝ}
    (h : ∀ᵐ ω ∂P, ∀ᶠ n in atTop, L n (Y ω) = 0) :
    ∃ n : ℕ, ∀ᵐ ω ∂P, L n (Y ω) = 0 := by
  let B (n : ℕ) : Submodule ℝ E := ⨅ i ≥ n, LinearMap.ker (L i)
  have e (n : ℕ) (x : E) : x ∈ B n ↔ ∀ i ≥ n, L i x = 0 := by
    simp [B,Submodule.mem_iInf]
  have m : Monotone B := by
    intro i j hij x hx
    exact (e _ _).mpr fun k hk => (e _ _).mp hx k (hij.trans hk)
  obtain ⟨n,hn⟩ := monotone_stabilizes_iff_noetherian.mpr
    (inferInstance : IsNoetherian ℝ E) (⟨B,m⟩ : ℕ →o Submodule ℝ E)
  refine ⟨n,?_⟩
  filter_upwards [h] with ω hω
  obtain ⟨i,hi⟩ := eventually_atTop.mp hω
  have he : B (max i n) = B n := (hn (max i n) (le_max_right i n)).symm
  have hy : Y ω ∈ B (max i n) :=
    (e _ _).mpr fun j hj => hi j ((le_max_left _ _).trans hj)
  rw [he] at hy
  exact (e _ _).mp hy _ le_rfl

#print axioms common

end NonLocalLib.Kernel.EventualSubspace
