module

public import NonLocalLib.Application.P10FurtherProduct
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Duality for signed integral operators on Lᵖ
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

namespace TimeFilter
variable {Ω : Set X} {T : ℝ} {g : X → ℝ}

variable {J : Type*} [MeasurableSpace J] (ν : Measure J) [IsProbabilityMeasure ν]
    [IsFiniteMeasure μ]
local notation "V" => Lp ℝ p μ
local notation "U" => Lp ℝ p (μ.prod ν)

def meanValue (u : U) (x : S) := ∫ y, u (x,y) ∂ν

theorem mean_mem (hp : p ≠ ∞) (u : U) :
    MemLp (meanValue ν u) p μ ∧
      (∫ x, ‖meanValue ν u x‖ ^ p.toReal ∂μ) ≤ ‖u‖ ^ p.toReal := by
  have hq : 1 ≤ p.toReal := by
    simpa only [ENNReal.toReal_one] using ENNReal.toReal_mono hp (Fact.out : 1 ≤ p)
  have hi := (Lp.memLp u).integrable (Fact.out : 1 ≤ p)
  have hj := (Lp.memLp u).integrable_norm_rpow (index_pos p).ne' hp
  have hm : StronglyMeasurable (meanValue ν u) := (Lp.stronglyMeasurable u).integral_prod_right'
  have hx : ∀ᵐ x ∂μ, ‖meanValue ν u x‖ ^ p.toReal ≤ ∫ y, ‖u (x,y)‖ ^ p.toReal ∂ν := by
    filter_upwards [hi.prod_right_ae,hj.prod_right_ae] with x hx hy
    apply (Real.rpow_le_rpow (norm_nonneg _) (norm_integral_le_integral_norm _)
      ENNReal.toReal_nonneg).trans
    have hz := row_bound (f := fun y => ‖u (x,y)‖) (w := fun _ => (1:ℝ))
      (μ := ν) measurable_const (fun _ => zero_le_one) (integrable_const _)
      (show (∫ _ : J, (1:ℝ) ∂ν) ≤ 1 by simp) (fun _ => norm_nonneg _)
      (by simpa only [one_mul] using hx.norm) (by simpa only [one_mul] using hy) hq
    simpa only [one_mul,Real.one_rpow] using hz
  have hmem : Integrable (fun x => ‖meanValue ν u x‖ ^ p.toReal) μ := by
    apply hj.integral_prod_left.mono' (hm.measurable.norm.pow_const _).aestronglyMeasurable
    filter_upwards [hx] with x ha
    rwa [Real.norm_of_nonneg (by positivity)]
  refine ⟨(integrable_norm_rpow_iff hm.aestronglyMeasurable (index_pos p).ne' hp).mp hmem,?_⟩
  rw [norm_power hp,integral_prod _ hj]
  exact integral_mono_ae hmem hj.integral_prod_left hx

def mean (μ : Measure S) [IsFiniteMeasure μ] (hp : p ≠ ∞) :
    Lp ℝ p (μ.prod ν) →L[ℝ] Lp ℝ p μ := by
  let B := fun u : Lp ℝ p (μ.prod ν) => (mean_mem ν hp u).1.toLp _
  have coe (u) : ⇑(B u) =ᵐ[μ] meanValue ν u := MemLp.coeFn_toLp _
  have hi (u : Lp ℝ p (μ.prod ν)) := ((Lp.memLp u).integrable (Fact.out : 1 ≤ p)).prod_right_ae
  let A : Lp ℝ p (μ.prod ν) →ₗ[ℝ] Lp ℝ p μ := {
    toFun := B
    map_add' := by
      intro u v
      apply Lp.ext
      filter_upwards [coe (u+v),coe u,coe v,Lp.coeFn_add (B u) (B v),
        Measure.ae_ae_of_ae_prod (Lp.coeFn_add u v),hi u,hi v] with x hx hu hv ha he hiu hiv
      rw [hx,ha,Pi.add_apply,hu,hv]
      unfold meanValue
      rw [←integral_add hiu hiv]
      exact integral_congr_ae he
    map_smul' := by
      intro c u
      apply Lp.ext
      filter_upwards [coe (c • u),coe u,Lp.coeFn_smul c (B u),
        Measure.ae_ae_of_ae_prod (Lp.coeFn_smul c u)] with x hx hu hs he
      change B (c • u) x = (c • B u : Lp ℝ p μ) x
      rw [hx,hs,Pi.smul_apply,hu]
      unfold meanValue
      rw [←integral_smul]
      exact integral_congr_ae he
  }
  apply A.mkContinuous 1
  intro u
  rw [one_mul]
  apply (Real.rpow_le_rpow_iff (norm_nonneg _) (norm_nonneg _)
    (ENNReal.toReal_pos (index_pos p).ne' hp)).mp
  rw [norm_power hp]
  apply LE.le.trans _ (mean_mem ν hp u).2
  apply le_of_eq
  apply integral_congr_ae
  filter_upwards [coe u] with x hx
  exact congrArg (fun a : ℝ => ‖a‖ ^ p.toReal) hx

theorem mean_coe (hp : p ≠ ∞) (u : U) :
    ⇑(mean ν μ hp u) =ᵐ[μ] (fun x => ∫ y, u (x,y) ∂ν) :=
  (mean_mem ν hp u).1.coeFn_toLp

end TimeFilter
end NonLocalLib.Application.P10.Periodic
