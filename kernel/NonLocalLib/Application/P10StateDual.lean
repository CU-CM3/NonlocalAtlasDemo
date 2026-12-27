module

public import NonLocalLib.Application.P10StateAlgebra
public import NonLocalLib.Application.P10StateSampling
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Transport of two-scale tests through the transpose
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.P10.Periodic.State
open MeasureTheory Filter Topology Set Metric
open scoped ENNReal NNReal RealInnerProductSpace

variable {V U Z : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup U] [NormedSpace ℝ U] [NormedAddCommGroup Z] [NormedSpace ℝ Z]

variable {V' U' Z' : Type*} [NormedAddCommGroup V'] [NormedSpace ℝ V']
  [NormedAddCommGroup U'] [NormedSpace ℝ U'] [NormedAddCommGroup Z'] [NormedSpace ℝ Z']


/-- Replace the right factor in a convergent pairing. -/
theorem perturb (B : V →L[ℝ] V' →L[ℝ] ℝ) {v : ℕ → V} {z w : ℕ → V'} {l : ℝ}
    (hv : ∃ c : ℝ, ∀ n, ‖v n‖ ≤ c) (hz : Tendsto (fun n => z n - w n) atTop (𝓝 0))
    (h : Tendsto (fun n => B (v n) (w n)) atTop (𝓝 l)) :
    Tendsto (fun n => B (v n) (z n)) atTop (𝓝 l) := by
  obtain ⟨c,hc⟩ := hv
  have ht : Tendsto (fun n => B (v n) (z n - w n)) atTop (𝓝 0) := by
    apply squeeze_zero_norm (fun n => ((B (v n)).le_opNorm _).trans
      (mul_le_mul_of_nonneg_right (B.le_of_opNorm_le le_rfl _ |>.trans
        (mul_le_mul_of_nonneg_left (hc n) (norm_nonneg _))) (norm_nonneg _)))
    simpa only [norm_zero,mul_zero] using hz.norm.const_mul (‖B‖ * c)
  simpa only [map_sub,sub_add_cancel,zero_add] using ht.add h

variable {R : Bridge U V Z} {T : Bridge U' V' Z'} {D : Pairing R T}

theorem Entry.limit_adjoint [CompleteSpace Z] (A : Entry D) (v : Z) (z : U') :
    D.limit (A.direct.effective v) z = D.limit v (A.dual.regular z) := by
  apply R.dense.induction_on v (p := fun x => D.limit (A.direct.effective x) z =
    D.limit x (A.dual.regular z))
  · exact isClosed_eq ((D.limit.flip z).continuous.comp A.direct.effective.continuous)
      (D.limit.flip (A.dual.regular z)).continuous
  intro u
  rw [A.direct.compatible]
  have h₁ := perturb D.bulk.flip ⟨‖z‖,fun n => T.le n z⟩ (A.direct.strong u)
    (D.onSamples (A.direct.regular u) z)
  have h₂ := perturb D.bulk ⟨‖u‖,fun n => R.le n u⟩ (A.dual.strong z)
    (D.onSamples u (A.dual.regular z))
  apply tendsto_nhds_unique _ h₂
  exact h₁.congr' (Eventually.of_forall fun n => A.adjoint n _ _)

def Tests (D : Pairing R T) (v : ℕ → V) (u : Z) : Prop :=
  ∀ z, Tendsto (fun n => D.bulk (v n) (T.sample n z)) atTop (𝓝 (D.limit u z))

theorem Entry.transfer [CompleteSpace Z] (A : Entry D) {v : ℕ → V} {u : Z}
    (hv : ∃ c : ℝ, ∀ n, ‖v n‖ ≤ c) (h : Tests D v u) :
    Tests D (fun n => A.direct.micro n (v n)) (A.direct.effective u) := by
  intro z
  rw [A.limit_adjoint]
  exact (perturb D.bulk hv (A.dual.strong z) (h _)).congr'
    (Eventually.of_forall fun n => (A.adjoint n _ _).symm)

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
    [MeasurableSpace X] [BorelSpace X] {m : Measure X} [m.IsAddHaarMeasure]
    {Y : Type*} [AddCommGroup Y] [MetricSpace Y] [IsTopologicalAddGroup Y]
    [SecondCountableTopology Y] [MeasurableSpace Y] [BorelSpace Y]
    [CompactSpace Y] {ν : Measure Y} [IsProbabilityMeasure ν] [ν.IsAddLeftInvariant]
    {Ω : Set X} [IsFiniteMeasure (m.restrict Ω)] {ε : ℕ → ℝ}
    {p : ℝ≥0∞} [Fact (1 ≤ p)]

local notation "μ" => m.restrict Ω

variable {q : ℝ≥0∞} [Fact (1 ≤ q)] [p.HolderConjugate q]

def Scales.pairing (S : Scales Ω Y) (m : Measure X) [m.IsAddHaarMeasure]
    [IsFiniteMeasure (m.restrict Ω)] (ν : Measure Y) [IsProbabilityMeasure ν]
    [ν.IsAddLeftInvariant] (hp : p ≠ ∞) (hq : q ≠ ∞) :
    Pairing (S.bridge m ν hp) (S.bridge m ν hq) where
  bulk := pair (m.restrict Ω) p q
  limit := cellPair ν (m.restrict Ω) p q
  onSamples := by
    intro u z
    have ht := test_limit ν S.openSet.measurableSet S.P (fun n => (S.positive n).ne')
      S.vanish (u := u) (w := fun n => reconstruct (m.restrict Ω) S.P (S.e n) u)
      (by simp) z
    change Tendsto _ _ (𝓝 (cellPair ν (m.restrict Ω) p q (includeTest ν _ u) z))
    rw [cellPair_eq]
    have he : (∫ x in Ω, ∫ y, includeTest ν (m.restrict Ω) u (x,y) * z x y ∂ν ∂m)
        = ∫ x in Ω, ∫ y, u x y * z x y ∂ν ∂m := by
      apply integral_congr_ae
      filter_upwards [Measure.ae_ae_of_ae_prod (includeTest_apply ν u)] with x hx
      apply integral_congr_ae
      filter_upwards [hx] with y hy
      rw [hy]
    rw [he]
    exact ht

end NonLocalLib.Application.P10.Periodic.State
