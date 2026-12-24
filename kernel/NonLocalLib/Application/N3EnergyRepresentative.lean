module

public import NonLocalLib.Application.N3EnergyCanonical
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# N3 · Almost-everywhere identity of the continuous representative

A countable subcover assembles the local estimates without
discarding an uncountable union of exceptional sets. This
supplies a representative of the original equivalence class,
independent of the function used for comparison.
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.N3.Mixed
open MeasureTheory Set Filter Topology Function NonLocalLib.Kernel.HalfRow
open scoped Classical NNReal

local notation "J" => Ioo (0 : ℝ) 1

open NonLocalLib.Kernel.BondScale NonLocalLib.Kernel.Isotropic
open NonLocalLib.Kernel
open Module

local notation "μ" => volume.restrict J
local notation "L" => Ico (0 : ℝ) 1

variable {v V : ℝ → ℝ} {x ε : ℝ}

theorem match_ae (osc : ∀ y ∈ J, SmallOscillation v y)
    (lim : ∀ y ∈ J, Tendsto v (nearAE y) (𝓝 (V y))) (he : 0 < ε) :
    ∀ᵐ y ∂μ, dist (v y) (V y) ≤ ε := by
  have existsU (x : J) : ∃ U : Set ℝ, IsOpen U ∧ (x : ℝ) ∈ U ∧
      ∀ᵐ y ∂volume, y ∈ U → dist (v y) (V y) ≤ ε := by
    obtain ⟨U,o,m,_,b⟩ := local_match osc lim x.property he
    exact ⟨U,o,m,b⟩
  choose U op mem b using existsU
  have c : J ⊆ ⋃ x : J, U x := fun y hy => mem_iUnion.mpr ⟨⟨y,hy⟩,mem ⟨y,hy⟩⟩
  obtain ⟨t,ct,sub⟩ := (HereditarilyLindelofSpace.isLindelof J).elim_countable_subcover U op c
  let : Countable t := ct.to_subtype
  have a : ∀ᵐ y ∂volume, ∀ x : t, y ∈ U x → dist (v y) (V y) ≤ ε :=
    ae_all_iff.mpr fun x => b x
  apply (ae_restrict_iff' measurableSet_Ioo).mpr
  filter_upwards [a] with y hy
  intro hy'
  obtain ⟨x,hx,h⟩ := mem_iUnion₂.mp (sub hy')
  exact hy ⟨x,hx⟩ h

theorem representative_eq (osc : ∀ y ∈ J, SmallOscillation v y)
    (lim : ∀ y ∈ J, Tendsto v (nearAE y) (𝓝 (V y))) : v =ᵐ[μ] V := by
  have a (n : ℕ) : ∀ᵐ y ∂μ, dist (v y) (V y) ≤ 1 / ((n:ℝ)+1) :=
    match_ae osc lim (by positivity)
  filter_upwards [ae_all_iff.mpr a] with y hy
  by_contra e
  have pos := dist_pos.mpr e
  obtain ⟨n,hn⟩ := exists_nat_gt (1/dist (v y) (V y))
  have i : 1/dist (v y) (V y) < (n:ℝ)+1 := by linarith
  rw [div_lt_iff₀ pos] at i
  have j := hy n
  rw [le_div_iff₀ (by positivity : (0:ℝ)<(n:ℝ)+1)] at j
  linarith

theorem continuous_version (osc : ∀ y ∈ J, SmallOscillation v y) :
    ∃ V : ℝ → ℝ, ContinuousOn V J ∧ v =ᵐ[μ] V ∧
      (∀ x ∉ J, V x = 0) ∧ ∀ x ∈ J, Tendsto v (nearAE x) (𝓝 (V x)) := by
  have l (x : J) := (osc x x.property).limit
  choose W h using l
  let V (x : ℝ) := if hx : x ∈ J then W ⟨x,hx⟩ else 0
  have t (x : ℝ) (hx : x ∈ J) : Tendsto v (nearAE x) (𝓝 (V x)) := by
    simp only [V,dite_eq_left hx]
    exact h ⟨x,hx⟩
  exact ⟨V,local_continuity osc t,representative_eq osc t,
    fun x hx => by simp only [V,dite_eq_right hx],t⟩

#print axioms continuous_version

end NonLocalLib.Application.N3.Mixed
