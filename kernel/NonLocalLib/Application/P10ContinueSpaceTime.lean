module

public import NonLocalLib.Application.P10ContinueTest
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Space–time tests and continuous solutions in the mixed Bochner space
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.P10.Periodic
open MeasureTheory Filter Set Topology
open scoped ENNReal

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
    [MeasurableSpace X] [BorelSpace X] {m : Measure X} [m.IsAddHaarMeasure]
    {Y : Type*} [AddCommGroup Y] [MetricSpace Y] [IsTopologicalAddGroup Y]
    [SecondCountableTopology Y] [MeasurableSpace Y] [BorelSpace Y]
    [CompactSpace Y] {ν : Measure Y} [IsProbabilityMeasure ν] [ν.IsAddLeftInvariant]
    {ε : ℕ → ℝ}
variable {S : Type*} [MeasurableSpace S] {μ : Measure S}
    {p : ℝ≥0∞} [Fact (1 ≤ p)] {C : ℝ} {k : S → S → ℝ}

open NonLocalLib.Kernel.LinearEvolution
variable {q : ℝ≥0∞} [Fact (1 ≤ q)] [p.HolderConjugate q] {T : ℝ}

theorem time_limit {u : ℕ → ℝ → Lp ℝ p μ} {v : ℕ → ℝ → Lp ℝ q μ} {f : ℝ → ℝ}
    {H : ℝ → ℝ} (hH : IntegrableOn H (Icc 0 T) volume)
    (hu : ∀ n, Continuous (u n)) (hv : ∀ n, StronglyMeasurable (v n))
    (hb : ∀ n t, t ∈ Icc 0 T → ‖u n t‖ * ‖v n t‖ ≤ H t)
    (h : ∀ t ∈ Icc 0 T, Tendsto (fun n => pair μ p q (u n t) (v n t)) atTop (𝓝 (f t))) :
    Tendsto (fun n => ∫ t in Icc 0 T, pair μ p q (u n t) (v n t)) atTop
      (𝓝 (∫ t in Icc 0 T, f t)) := by
  apply tendsto_integral_of_dominated_convergence _ _ (hH.const_mul ‖pair μ p q‖)
  · intro n
    filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
    apply ((pair μ p q (u n t)).le_opNorm (v n t)).trans
    apply (mul_le_mul_of_nonneg_right ((pair μ p q).le_opNorm (u n t))
      (norm_nonneg _)).trans
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (hb n t ht) (norm_nonneg _)
  · filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht using h t ht
  intro n
  exact ((continuous_fst.clm_apply continuous_snd).comp_stronglyMeasurable
    (((pair μ p q).continuous.comp (hu n)).stronglyMeasurable.prodMk (hv n))).aestronglyMeasurable

theorem prop_solve {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] [CompleteSpace W]
    (A : W →L[ℝ] W) (x : W) :
    Solves A 0 x T (fun t => prop A t x) := by
  refine ⟨prop_zero _ _,?_⟩
  intro t _
  have h := (prop_deriv A t).clm_apply (hasDerivAt_const t x)
  rw [map_zero,add_zero] at h
  rw [Pi.zero_apply,add_zero]
  exact h.hasDerivWithinAt

theorem prop_eq {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] [CompleteSpace W]
    {A : W →L[ℝ] W} {x : W} {u : ℝ → W} (h : Solves A 0 x T u) {t : ℝ} (ht : t ∈ Icc 0 T) :
    u t = prop A t x :=
  (h.eq_response continuousOn_const ht).trans
    ((prop_solve A x).eq_response continuousOn_const ht).symm

section Tests
variable {Ω : Set X}
local notation "μ₀" => m.restrict Ω

theorem spacetime (ν : Measure Y) [IsProbabilityMeasure ν] [ν.IsAddLeftInvariant]
    (hΩ : MeasurableSet Ω) (P : Cell X Y) (he : ∀ n, ε n ≠ 0) (hε : Tendsto ε atTop (𝓝 0))
    {w : ℕ → ℝ → Lp ℝ p μ₀} {u : ℝ → Lp C(Y,ℝ) p μ₀}
    (hc : ∀ n, Continuous (w n))
    (hw : ∀ t ∈ Icc 0 T, Tendsto (fun n => ‖w n t - reconstruct μ₀ P (ε n) (u t)‖) atTop (𝓝 0))
    (hb : ∀ n t, t ∈ Icc 0 T → ‖w n t‖ ≤ C)
    (ψ : ℝ → Lp C(Y,ℝ) q μ₀) (hm : StronglyMeasurable ψ)
    (hi : MemLp ψ q (volume.restrict (Icc 0 T))) :
    Tendsto (fun n => ∫ t in Icc 0 T,
      pair μ₀ p q (w n t) (reconstruct μ₀ P (ε n) (ψ t))) atTop
      (𝓝 (∫ t in Icc 0 T, ∫ x in Ω, ∫ y, u t x y * ψ t x y ∂ν ∂m)) := by
  apply time_limit (v := fun n t => reconstruct μ₀ P (ε n) (ψ t))
    ((hi.integrable (Fact.out : 1 ≤ q)).norm.const_mul C) hc
    (fun n => (reconstruct μ₀ P (ε n)).continuous.comp_stronglyMeasurable hm)
  · intro n t ht
    apply mul_le_mul (hb n t ht) _ (norm_nonneg _) ((norm_nonneg _).trans (hb n t ht))
    simpa only [one_mul] using (reconstruct μ₀ P (ε n)).le_of_opNorm_le
      (reconstruct_norm μ₀ P (ε n)) (ψ t)
  exact fun t ht => test_limit ν hΩ P he hε (hw t ht) (ψ t)

end Tests

end NonLocalLib.Application.P10.Periodic
