module

public import NonLocalLib.Application.H3FifthDilationObstruction

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# H3 · A scaling identity for moduli forces nonvanishing
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.H3Fifth

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ENNReal
variable {Ω W I : Type*} [MeasurableSpace Ω] [MeasurableSpace W]
    {P : Measure Ω} {Q : Measure W} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    {β c t s r x u v δ ε : ℝ}
open Real
namespace Orbit
variable {z : ℂ} {g d : ℝ → ℝ} {a b h L R p : ℝ}

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {F : V → ℝ} {T : V ≃L[ℝ] V} {B q : ℝ}
open Kinetic
variable [ProperSpace V] [Nontrivial V] {ψ φ : V → ℂ} {κ : ℝ}

/-- Necessary characteristic-function identity for operator stability,
allowing arbitrary centering. -/
def ModulusLaw (φ : V → ℂ) : Prop :=
  ∀ u : ℝ, 0 < u → ∃ T : V ≃L[ℝ] V, ∀ v, ‖φ (T v)‖ = ‖φ v‖^u

theorem ModulusLaw.contract (hm : ModulusLaw φ) (hc : Continuous φ)
    (h₀ : φ 0 = 1) (hs : ∀ v ≠ 0, ‖φ v‖ < 1) :
    ∃ (r : ℝ) (T : V ≃L[ℝ] V), 0 < r ∧
      (∀ x, 2*‖T x‖ ≤ ‖x‖) ∧ (∀ v, ‖φ (T v)‖ = ‖φ v‖^r) := by
  have ha : {x | 1/2 < ‖φ x‖} ∈ 𝓝 (0:V) :=
    hc.norm.continuousAt.preimage_mem_nhds (lt_mem_nhds (by rw [h₀,norm_one]; norm_num))
  obtain ⟨δ,hδ,hb⟩ := Metric.nhds_basis_closedBall.mem_iff.mp ha
  let f (v : V) := ‖φ (δ • v)‖
  have hf : Continuous f := (hc.comp (continuous_const.smul continuous_id')).norm
  obtain ⟨v,hv,hmax⟩ := (isCompact_sphere (0:V) (1/2)).exists_isMaxOn
    (NormedSpace.sphere_nonempty.mpr (by norm_num)) hf.continuousOn
  have hn : v ≠ 0 := by
    intro he
    simp [he] at hv
  have hlt : f v < 1 := hs _ (smul_ne_zero hδ.ne' hn)
  have hcont : Continuous (fun u : ℝ => (1/2:ℝ)^u) := by fun_prop
  have hh : ∀ᶠ u : ℝ in 𝓝[>] (0:ℝ), f v < (1/2:ℝ)^u :=
    (hcont.continuousWithinAt (x := 0) (s := Ioi 0)).tendsto.eventually
      (lt_mem_nhds (by rwa [Real.rpow_zero]))
  have hpos : ∀ᶠ u : ℝ in 𝓝[>] (0:ℝ), 0 < u := self_mem_nhdsWithin
  obtain ⟨r,hr,hr'⟩ := (hpos.and hh).exists
  obtain ⟨T,he⟩ := hm r hr
  refine ⟨r,T,hr,contract_of_ball T ?_,he⟩
  intro y hy hty
  have h₁ : f (T y) ≤ f v := hmax (by simpa [Metric.mem_sphere] using hty)
  have h₂ : 1/2 < ‖φ (δ • y)‖ := by
    apply hb
    rw [Metric.mem_closedBall,dist_zero_right,norm_smul,Real.norm_of_nonneg hδ.le]
    exact mul_le_of_le_one_right hδ.le hy
  change ‖φ (δ • T y)‖ ≤ _ at h₁
  rw [← map_smul,he] at h₁
  exact hr'.not_ge ((Real.rpow_le_rpow (by norm_num) h₂.le (le_of_lt hr)).trans h₁)

theorem ModulusLaw.positive (hm : ModulusLaw φ) (hc : Continuous φ)
    (h₀ : φ 0 = 1) (hs : ∀ v ≠ 0, ‖φ v‖ < 1) (x : V) : 0 < ‖φ x‖ := by
  obtain ⟨r,T,hr,hT,he⟩ := hm.contract hc h₀ hs
  have ha : {v | 0 < ‖φ v‖} ∈ 𝓝 (0:V) :=
    hc.norm.continuousAt.preimage_mem_nhds (lt_mem_nhds (by simp [h₀]))
  obtain ⟨δ,hδ,hb⟩ := Metric.nhds_basis_closedBall.mem_iff.mp ha
  have aux (n : ℕ) (y : V) (hy : ‖y‖ ≤ (2:ℝ)^n * δ) : 0 < ‖φ y‖ := by
    induction n generalizing y with
    | zero =>
      apply hb
      simpa using hy
    | succ n ih =>
      rw [pow_succ] at hy
      have hp := ih (T y) (by linarith [hT y])
      rw [he] at hp
      by_contra! hn
      rw [le_antisymm hn (norm_nonneg _),Real.zero_rpow hr.ne'] at hp
      exact lt_irrefl _ hp
  obtain ⟨n,hn⟩ := pow_unbounded_of_one_lt (‖x‖/δ) one_lt_two
  exact aux n x ((div_lt_iff₀ hδ).mp hn).le

#print axioms ModulusLaw.positive

end Orbit

end NonLocalLib.Application.H3Fifth
