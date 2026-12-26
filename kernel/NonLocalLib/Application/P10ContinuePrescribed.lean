module

public import NonLocalLib.Application.P10ContinueSpaceTime
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The scalar two-scale limit for prescribed periodic initial data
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
open NonLocalLib.Kernel.LinearEvolution
namespace Coeff
variable {Ω : Set X} {B C : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    [IsFiniteMeasure (m.restrict Ω)] (D : Coeff (m.restrict Ω) Y C B)
    (ν : Measure Y) [IsProbabilityMeasure ν] [ν.IsAddLeftInvariant]
    (P : Cell X Y) (hp : p ≠ ∞)

local notation "μ" => m.restrict Ω
local notation "U" => Lp C(Y,ℝ) p μ
local notation "V" => Lp ℝ p μ

variable {q : ℝ≥0∞} [Fact (1 ≤ q)] [p.HolderConjugate q] {T : ℝ}

def path (u₀ : U) (e t : ℝ) : V :=
  prop (D.atScale P hp e) t (reconstruct μ P e u₀)

omit [FiniteDimensional ℝ X] [m.IsAddHaarMeasure] [IsTopologicalAddGroup Y]
    [MeasurableSpace Y] [BorelSpace Y] in
theorem path_bound (u₀ : U) (e t : ℝ) (ht : t ∈ Icc 0 T) :
    ‖D.path P hp u₀ e t‖ ≤ Real.exp ((C+C)*B*T) * ‖u₀‖ := by
  have hb := D.op_bound P hp e
  have hC := D.kernel_bound.positive
  have hB := D.pos
  apply (prop_bound hb ht.1 _).trans
  apply mul_le_mul (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ht.2 (by positivity))) _
    (norm_nonneg _) (Real.exp_pos _).le
  simpa only [one_mul] using
    (reconstruct μ P e).le_of_opNorm_le (reconstruct_norm μ P e) u₀

-- claim: P10-t1-1@1
/-- Theorem 1.1 with all tests in Definitions 2.3 and 2.5.
The second test family is written in the iterated Bochner space
of time-dependent Lᵖ′(Ω;C(Y)) fields. The functions of y are periodic
via a continuous quotient map. There is no subsequence selection.
The convolution and pointwise products are given in on_micro and
on_effective. The proof also allows signed even kernels. -/
theorem two_scale (hΩ : MeasurableSet Ω) (he : ∀ n, ε n ≠ 0)
    (hε : Tendsto ε atTop (𝓝 0)) (u₀ : U) :
    (∀ n, Solves (D.atScale P hp (ε n)) 0 (reconstruct μ P (ε n) u₀) T
      (D.path P hp u₀ (ε n))) ∧
    Solves (D.effective ν hp) 0 u₀ T (D.limitSolution ν hp u₀) ∧
    (∀ t ∈ Icc 0 T, Tendsto (fun n =>
      ‖D.path P hp u₀ (ε n) t - reconstruct μ P (ε n) (D.limitSolution ν hp u₀ t)‖)
      atTop (𝓝 0)) ∧
    (∀ t ∈ Icc 0 T, ∀ ψ : Lp C(Y,ℝ) q μ,
      Tendsto (fun n => ∫ x in Ω, D.path P hp u₀ (ε n) t x * ψ x (P.phase (ε n) x) ∂m)
        atTop (𝓝 (∫ x in Ω, ∫ y, D.limitSolution ν hp u₀ t x y * ψ x y ∂ν ∂m))) ∧
    (∀ ψ : ℝ → Lp C(Y,ℝ) q μ, StronglyMeasurable ψ →
      MemLp ψ q (volume.restrict (Icc 0 T)) →
      Tendsto (fun n => ∫ t in Icc 0 T,
        ∫ x in Ω, D.path P hp u₀ (ε n) t x * ψ t x (P.phase (ε n) x) ∂m)
        atTop (𝓝 (∫ t in Icc 0 T, ∫ x in Ω, ∫ y,
          D.limitSolution ν hp u₀ t x y * ψ t x y ∂ν ∂m))) := by
  have hw (n) : Solves (D.atScale P hp (ε n)) 0 (reconstruct μ P (ε n) u₀) T
      (D.path P hp u₀ (ε n)) := prop_solve _ _
  have ht := D.reconstruction (T := T) ν P hp hΩ he hε u₀
  have hlim := ht.2.2.2 _ hw
  have test (e : ℝ) (z : V) (ψ : Lp C(Y,ℝ) q μ) :
      pair μ p q z (reconstruct μ P e ψ) = ∫ x in Ω, z x * ψ x (P.phase e x) ∂m := by
    rw [pair_eq]
    apply integral_congr_ae
    filter_upwards [reconstruct_coe μ P e ψ] with x hx
    rw [hx]
  refine ⟨hw,ht.2.1,hlim,?_,?_⟩
  · intro t h ψ
    have hl := test_limit ν hΩ P he hε (hlim t h) ψ
    simp_rw [test] at hl
    exact hl
  · intro ψ hm hi
    have hc (n : ℕ) : Continuous (D.path P hp u₀ (ε n)) :=
      (prop_continuous _).clm_apply continuous_const
    have hs := spacetime ν hΩ P he hε hc hlim (fun n => D.path_bound P hp u₀ (ε n)) ψ hm hi
    simp_rw [test] at hs
    exact hs

#print axioms two_scale
end Coeff

end NonLocalLib.Application.P10.Periodic
