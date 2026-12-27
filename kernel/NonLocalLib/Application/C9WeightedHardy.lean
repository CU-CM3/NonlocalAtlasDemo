module

public import NonLocalLib.Application.C9WeightedStrong
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The fractional Hardy inequality for every function in the Bessel range
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.C9.Weighted
open MeasureTheory Filter Topology Set Metric
open Real
open scoped ENNReal NNReal Classical BigOperators

open scoped FourierTransform RealInnerProductSpace ComplexConjugate SchwartzMap
open NonLocalLib.Kernel

variable {n : ℕ} {s a b c d C t r : ℝ}
local notation "X" => Space n

open C9.Embedding Scale Rotation
open Dirichlet hiding far
open C10.Inversion (area)
open scoped ContDiff

variable {u f v : Space n → ℝ} {z w : Space n → ℂ} {p q : ℝ≥0∞}

open C10.Average

variable {U V W : Field n} {T : Field n →L[ℝ] Field n}

variable [Fact (1 ≤ ENNReal.ofReal r)]


theorem weighted_eq (s r : ℝ) (u : X → ℝ) (x : X) :
    ‖weight s x * u x‖^r = |u x|^r * ‖x‖^(-(s*r)) := by
  rw [norm_mul,Real.norm_of_nonneg (weight_nn _ _),Real.norm_eq_abs,
    Real.mul_rpow (weight_nn _ _) (abs_nonneg _),weight,← Real.rpow_mul (norm_nonneg _),
    neg_mul,mul_comm]

omit [Fact (1 ≤ ENNReal.ofReal r)] in
theorem vector_energy (hr : 0 < r) (V : LpV n r) :
    (∫ x, ‖V x‖^r) = ‖V‖^r := by
  have he := (Lp.memLp V).eLpNorm_eq_integral_rpow_norm
    (ENNReal.ofReal_pos.mpr hr).ne' ENNReal.ofReal_ne_top
  have hi : 0 ≤ ∫ x, ‖V x‖^r :=
    integral_nonneg fun x => Real.rpow_nonneg (norm_nonneg _) _
  rw [ENNReal.toReal_ofReal hr.le] at he
  rw [Lp.norm_def,he,ENNReal.toReal_ofReal (Real.rpow_nonneg hi _),Real.rpow_inv_rpow hi hr.ne']

variable [NeZero n]

theorem hardy_graph (hs : 0 < s) (hl : s < 1) (hr : 1 < r) (hsub : s*r < n) :
    ∃ B : ℝ, 0 < B ∧ ∀ z : Graph n r, XS s z →
      InP r (fun x => weight s x * z.fst x) ∧
      size r (fun x => weight s x * z.fst x) ≤ B * ‖z.snd‖ := by
  obtain ⟨C,hC,h⟩ := represent_tests (n:=n) hs hl hr
  obtain ⟨A,hA,he⟩ := weighted_bound hs hr hsub
  refine ⟨A*C,by positivity,?_⟩
  suffices htest : ∀ z : Graph n r, Test s z →
      InP r (fun x => weight s x * z.fst x) ∧
      size r (fun x => weight s x * z.fst x) ≤ A*C * ‖z.snd‖ from
    fun _ hz => pass_weight (one_pos.trans hr) (weight_meas s) htest hz
  rintro z ⟨u,hd,hc,hu,hv⟩
  obtain ⟨g,hg,hi,hb,hh⟩ := h u z.snd hd hc hv
  obtain ⟨hj,hk⟩ := he g u hg.measurable hi hd.continuous.measurable hh.controls
  have eq : (fun x => weight s x * z.fst x) =ᵐ[volume] (fun x => weight s x * u x) :=
    (EventuallyEq.refl (ae (volume : Measure X)) (weight s)).mul hu
  refine ⟨hj.ae_eq eq.symm,?_⟩
  rw [size_congr _ eq,mul_assoc]
  exact hk.trans (mul_le_mul_of_nonneg_left hb hA.le)

-- claim: C9-t1-9@1
/-- Theorem 1.9. The weight is centered at zero. Its value at the
single point zero has no effect on the integral. Absolute integrability
is included, and the right side uses the full Euclidean vector field. -/
theorem fractional_hardy (hs : 0 < s) (hl : s < 1) (hr : 1 < r) (hsub : s*r < n) :
    ∃ C : ℝ, 0 < C ∧ ∀ u : X → ℝ, BesselRange s u (ENNReal.ofReal r) →
      ∃ z : Graph n r, Realizes s u z ∧
        Integrable (fun x => |u x|^r * ‖x‖^(-(s*r))) ∧
        (∫ x, |u x|^r * ‖x‖^(-(s*r))) ≤ C * ∫ x, ‖z.snd x‖^r := by
  obtain ⟨B,hB,h⟩ := hardy_graph hs hl hr hsub
  refine ⟨B^r,by positivity,?_⟩
  intro u hu
  obtain ⟨z,⟨hz,he⟩,_⟩ := (bessel_graph hs hl hr u).mp hu
  obtain ⟨hi,hb⟩ := h z hz
  have eq : (fun x => weight s x * z.fst x) =ᵐ[volume] fun x => weight s x * u x := by
    filter_upwards [he] with x hx
    rw [hx]
  have hj := hi.ae_eq eq
  have hp := one_pos.trans hr
  refine ⟨z,⟨hz,he⟩,?_,?_⟩
  · simpa only [weighted_eq] using (mem_iff hp hj.aestronglyMeasurable).mp hj
  have hk := Real.rpow_le_rpow (size_nn _ _) hb hp.le
  rw [size_congr _ eq,← moment_size hp hj,Real.mul_rpow hB.le (norm_nonneg _)] at hk
  simpa only [moment,weighted_eq,vector_energy hp] using hk

#print axioms fractional_hardy

end NonLocalLib.Application.C9.Weighted
