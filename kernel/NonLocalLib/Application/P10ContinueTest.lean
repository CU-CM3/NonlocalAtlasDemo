module

public import NonLocalLib.Application.P10ContinueEvolution
public import Mathlib.MeasureTheory.Function.Holder
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Testing the strong reconstruction against arbitrary periodic functions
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

variable {q : ℝ≥0∞} [Fact (1 ≤ q)] [p.HolderConjugate q]

def pair (μ : Measure S) (p q : ℝ≥0∞) [Fact (1 ≤ p)] [Fact (1 ≤ q)] [p.HolderConjugate q] :=
  (ContinuousLinearMap.mul ℝ ℝ).lpPairing μ p q

theorem pair_eq (u : Lp ℝ p μ) (v : Lp ℝ q μ) :
    pair μ p q u v = ∫ x, u x * v x ∂μ :=
  (ContinuousLinearMap.mul ℝ ℝ).lpPairing_eq_integral u v

theorem pair_perturb {u w : ℕ → Lp ℝ p μ} {v : ℕ → Lp ℝ q μ} {A L : ℝ}
    (hv : ∀ n, ‖v n‖ ≤ A)
    (hw : Tendsto (fun n => ‖u n - w n‖) atTop (𝓝 0))
    (h : Tendsto (fun n => pair μ p q (w n) (v n)) atTop (𝓝 L)) :
    Tendsto (fun n => pair μ p q (u n) (v n)) atTop (𝓝 L) := by
  have hd : Tendsto (fun n => pair μ p q (u n - w n) (v n)) atTop (𝓝 0) := by
    have ht := (hw.const_mul ‖pair μ p q‖).mul_const A
    rw [mul_zero,zero_mul] at ht
    apply squeeze_zero_norm _ ht
    intro n
    apply ((pair μ p q (u n - w n)).le_opNorm (v n)).trans
    exact mul_le_mul ((pair μ p q).le_opNorm _) (hv n) (norm_nonneg _) (by positivity)
  have hm := hd.add h
  rw [zero_add] at hm
  apply hm.congr' (Eventually.of_forall fun n => ?_)
  rw [map_sub]
  exact sub_add_cancel _ _

variable {Ω : Set X}
local notation "μ₀" => m.restrict Ω

theorem test_limit (ν : Measure Y) [IsProbabilityMeasure ν] [ν.IsAddLeftInvariant]
    (hΩ : MeasurableSet Ω) (P : Cell X Y) (he : ∀ n, ε n ≠ 0) (hε : Tendsto ε atTop (𝓝 0))
    {w : ℕ → Lp ℝ p μ₀} {u : Lp C(Y,ℝ) p μ₀}
    (hw : Tendsto (fun n => ‖w n - reconstruct μ₀ P (ε n) u‖) atTop (𝓝 0))
    (ψ : Lp C(Y,ℝ) q μ₀) :
    Tendsto (fun n => pair μ₀ p q (w n) (reconstruct μ₀ P (ε n) ψ)) atTop
      (𝓝 (∫ x in Ω, ∫ y, u x y * ψ x y ∂ν ∂m)) := by
  apply pair_perturb (A := ‖ψ‖) _ hw
  · have hi : IntegrableOn (fun x => u x * ψ x) Ω m :=
      (Lp.memLp u).integrable_mul (Lp.memLp ψ)
    have ht := average_on ν hΩ P hi he hε
    refine ht.congr' (Eventually.of_forall fun n => ?_)
    dsimp only
    rw [pair_eq]
    apply integral_congr_ae
    filter_upwards [reconstruct_coe μ₀ P (ε n) u,reconstruct_coe μ₀ P (ε n) ψ]
      with x hx hy
    rw [hx,hy]
    rfl
  · intro n
    simpa only [one_mul] using (reconstruct μ₀ P (ε n)).le_of_opNorm_le
      (reconstruct_norm μ₀ P (ε n)) ψ

end NonLocalLib.Application.P10.Periodic
