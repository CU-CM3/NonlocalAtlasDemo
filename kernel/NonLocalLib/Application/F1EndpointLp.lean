module

public import NonLocalLib.Application.F1EndpointRepresentative
public import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
public import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Identify the critical moment with the real Lq norm in Mathlib
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.F1.Endpoint
open MeasureTheory Filter Topology Set Metric
open Real
open scoped ENNReal NNReal Classical BigOperators

variable {d : ℕ} {p s q θ r a b c x y z t : ℝ} {k n : ℕ}
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : E → ℝ} {X Y : E}
variable [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]
open Module
namespace Region
variable {D : Region E}
variable {μ : Measure E} [IsProbabilityMeasure μ]

omit [NormedAddCommGroup E] [NormedSpace ℝ E] [BorelSpace E] [FiniteDimensional ℝ E] in
theorem to_Lp (g : Orders d s p) (hf : Integrable f μ)
    (hv : Integrable (deviation (critical d s p) a f) μ) :
    MemLp f (ENNReal.ofReal (critical d s p)) μ ∧
    lpNorm (fun x => f x-a) (ENNReal.ofReal (critical d s p)) μ ^ p =
      (∫ x, deviation (critical d s p) a f x ∂μ)^ratio d s p := by
  have u : AEStronglyMeasurable (fun x => f x-a) μ :=
    (hf.sub (integrable_const a)).aestronglyMeasurable
  have k := ENNReal.ofReal_ne_zero_iff.mpr g.qpos
  have m : MemLp (fun x => f x-a) (ENNReal.ofReal (critical d s p)) μ := by
    apply (integrable_norm_rpow_iff u k ENNReal.ofReal_ne_top).mp
    simp only [ENNReal.toReal_ofReal g.qpos.le,Real.norm_eq_abs]
    exact hv
  constructor
  · exact (m.add (memLp_const a)).ae_eq (Eventually.of_forall fun x => sub_add_cancel (f x) a)
  rw [lpNorm_eq_integral_norm_rpow_toReal k ENNReal.ofReal_ne_top u,
    ENNReal.toReal_ofReal g.qpos.le]
  simp only [Real.norm_eq_abs]
  have h : 0 ≤ ∫ x, |f x-a|^(critical d s p) ∂μ :=
    integral_nonneg fun x => Real.rpow_nonneg (abs_nonneg _) _
  have e : (critical d s p)⁻¹*p = ratio d s p := by
    rw [critical,inv_div,div_mul_cancel₀ _ g.pos.ne']
  rw [← Real.rpow_mul h,e]
  rfl

theorem norm_form (g : Orders (finrank ℝ E) s p)
    (hf : MemLp f (ENNReal.ofReal p) D.μ) (he : Integrable (kernel s p f) D.pairs) :
    MemLp f (ENNReal.ofReal (critical (finrank ℝ E) s p)) D.μ ∧
    D.denom⁻¹ * (((finrank ℝ E:ℝ)-s*p)^(p-1)/(1-s)) *
      lpNorm (fun x => f x-D.center f) (ENNReal.ofReal (critical (finrank ℝ E) s p)) D.μ ^ p ≤
        D.energy s p f := by
  have hu := hf.integrable (ENNReal.one_le_ofReal.mpr g.one)
  obtain ⟨hi,l⟩ := representatives g hu he
  obtain ⟨m,v⟩ := to_Lp g hu hi
  exact ⟨m,by rw [v];exact l⟩

end Region

end NonLocalLib.Application.F1.Endpoint
