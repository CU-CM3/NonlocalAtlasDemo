module

public import NonLocalLib.Application.G8InteriorProbe
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The signed kernel identity for a weak gradient
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.G8.Interior
open MeasureTheory Filter Topology Set Metric
open Module
open scoped ENNReal NNReal RealInnerProductSpace Pointwise Classical ContDiff

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {x y z p q v w : E} {R r s t a b c d A B C M L K σ : ℝ} {i j k : ℕ}
variable {Ω U : Set E} {u F ψ : E → ℝ} {G : E → E →L[ℝ] ℝ}
variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {μ : Measure E}
variable {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y] {g : E → Y} {P : E → Y}

def avg (μ : Measure E) (g : E → Y) (r : ℝ) (x : E) :=
  (r^(finrank ℝ E))⁻¹ • ∫ y, weight (coord x r y) • g y ∂μ

def wave (μ : Measure E) (P : E → Y) (F : E → ℝ) (r : ℝ) (x : E) :=
  (r^(finrank ℝ E))⁻¹ • ∫ y, F y • P (coord x r y) ∂μ

theorem scale_int (hg : Integrable g μ) (x : E) (r : ℝ) :
    Integrable (fun y => weight (coord x r y) • g y) μ := by
  obtain ⟨C,hC⟩ := weight_smooth.continuous.bounded_above_of_compact_support
    (weight_compact (E:=E))
  exact hg.bdd_smul C (weight_smooth.continuous.comp (coord_smooth x r).continuous).aestronglyMeasurable
    (Eventually.of_forall fun _ => hC _)

theorem wave_int (hF : Integrable F μ) (hP : Continuous P)
    (hk : HasCompactSupport P) (x : E) (r : ℝ) :
    Integrable (fun y => F y • P (coord x r y)) μ := by
  obtain ⟨C,hC⟩ := hP.bounded_above_of_compact_support hk
  exact hF.smul_bdd C (hP.comp (coord_smooth x r).continuous).aestronglyMeasurable
    (Eventually.of_forall fun _ => hC _)

omit [FiniteDimensional ℝ E] [BorelSpace E] in
theorem eval_int (hg : Integrable G μ) (v : E) : Integrable (fun y => G y v) μ :=
  (ContinuousLinearMap.apply ℝ ℝ v).integrable_comp hg

omit [FiniteDimensional ℝ E] in
theorem Test.times (h : Test Ω ψ) (hf : Integrable F μ) :
    Integrable (fun y => ψ y * F y) μ := by
  obtain ⟨C,hC⟩ := h.smooth.continuous.bounded_above_of_compact_support h.compact
  exact hf.bdd_mul h.smooth.continuous.aestronglyMeasurable (Eventually.of_forall hC)

theorem Weak.shell (h : Weak μ Ω u G F) (hr : 0 < r)
    (hi : closedBall x r ⊆ Ω) (b : OrthonormalBasis (Fin (finrank ℝ E)) ℝ E) (v : E) :
    (∫ y, r⁻¹ * (weight (coord x r y) - 2^(finrank ℝ E)*weight (coord x (r/2) y)) *
      G y v ∂μ) = -(∫ y, F y * probe x r v y ∂μ) := by
  rw [← h.poisson _ (probe_test hr hi v) b]
  simp_rw [← probe_div b,Finset.sum_mul]
  rw [integral_finsetSum]
  · refine Finset.sum_congr rfl fun i _ => ?_
    rw [h.curl (probe_test hr hi (b i))]
    exact integral_congr_ae (Eventually.of_forall fun y => by
      dsimp only
      rw [probe_symm _ _ (b i) _ v])
  exact fun i _ => ((probe_test hr hi _).diff _).times (eval_int h.grad v)

theorem Weak.increment (h : Weak μ Ω u G F) (hr : 0 < r)
    (hi : closedBall x r ⊆ Ω) :
    avg μ G (r/2) x - avg μ G r x = r • wave μ field F r x := by
  ext v
  have h₀ := h.shell hr hi (stdOrthonormalBasis ℝ E) v
  simp_rw [mul_assoc r⁻¹,sub_mul,mul_assoc ((2:ℝ)^(finrank ℝ E))] at h₀
  rw [integral_const_mul,integral_sub
    (show Integrable (fun y => weight (coord x r y) * G y v) μ from scale_int (eval_int h.grad v) x r)
    ((show Integrable (fun y => weight (coord x (r/2) y) * G y v) μ from
      scale_int (eval_int h.grad v) x (r/2)).const_mul _),integral_const_mul] at h₀
  have ds (A B : E →L[ℝ] ℝ) : (A-B) v = A v - B v := rfl
  have dc (t : ℝ) (A : E →L[ℝ] ℝ) : (t • A) v = t * A v := rfl
  simp only [avg,wave,ds,dc,
    ContinuousLinearMap.integral_apply (scale_int h.grad _ _),
    ContinuousLinearMap.integral_apply (wave_int h.source field_smooth.continuous field_compact _ _)]
  unfold probe at h₀
  rw [div_pow]
  field_simp at h₀ ⊢
  linarith only [h₀]

end NonLocalLib.Application.G8.Interior
