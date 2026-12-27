module

public import NonLocalLib.Application.G8EquationFlux
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# L² cost of local oscillations and integral gradient mass
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.G8.WeightedEq
open MeasureTheory Filter Topology Set Metric
open Module Interior Balls Balls.Variational
open scoped ENNReal NNReal RealInnerProductSpace Pointwise Classical ContDiff

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {x y z p q v w : E} {R r s t a b c d A B C M L K σ : ℝ} {i j k : ℕ}
variable {Ω U : Set E} {u F ψ : E → ℝ} {G : E → E →L[ℝ] ℝ}
variable [MeasurableSpace E] [BorelSpace E] {μ : Measure E}
variable [FiniteDimensional ℝ E] [μ.IsAddHaarMeasure]
local notation "dim" => finrank ℝ E
local notation "vol₁" => μ.real (ball (0:E) 1)
variable {γ ρ W : E → ℝ} {ι : Type*} [Fintype ι] {p₀ : ι → E} {g : ι → ℝ}
local notation "m" => μ.restrict Ω
local notation "𝓥" => Lp ℝ 2 m
local notation "𝓓" => Lp (E →L[ℝ] ℝ) 2 m
variable {f : Lp ℝ 2 (μ.restrict Ω) × Lp (E →L[ℝ] ℝ) 2 (μ.restrict Ω)}

local notation "O" => Ω \ range p₀
local notation "J" => LinearIsometryEquiv.symm (InnerProductSpace.toDual ℝ E)

omit [FiniteDimensional ℝ E] [μ.IsAddHaarMeasure] [BorelSpace E] in
theorem energy_space (D : Densities μ Ω γ ρ) (hf : admissible μ Ω γ f) :
    Weighted μ Ω γ f.1 f.2 :=
  ⟨graph_h1 hf.1,D.base.mono (fun _ e => zero_le_one.trans e),hf.2⟩

variable [Nontrivial E]

theorem amount_square (Z : Label μ Ω γ z a L R) (H : Weighted μ Ω γ f.1 f.2)
    (hr : 0 < r) (hr' : r ≤ R) :
    amount μ (grad μ Ω f) r z ^ 2 ≤
      r^dim * Balls.unit μ * (L * r^a * energy μ Ω γ f.2) := by
  let := Balls.finite μ z r
  have he : amount μ (grad μ Ω f) r z = ∫ y in ball z r, ‖f.2 y‖ ∂μ := by
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem measurableSet_ball] with y hy
    rw [grad,indicator_of_mem (Z.subset hr' hy)]
  rw [he]
  have hG := (restrict_square H.grad (Z.subset hr')).norm
  have h := square_bound (hG.integrable (by norm_num)) hG.integrable_sq
  rw [Measure.real,Measure.restrict_apply_univ,← Measure.real,volume_formula μ z hr] at h
  exact h.trans (mul_le_mul_of_nonneg_left (gradient_estimate Z H hr hr')
    (mul_nonneg (by positivity) (unit_pos μ).le))

theorem point_cost {v : E → ℝ} (hr : 0 < r) (hd : dist q z = r/2)
    (hs : MemLp v 2 (μ.restrict (ball z r))) (he : v =ᵐ[μ.restrict (ball z r)] u)
    (hw : ∀ y ∈ ball q (r/8), |u y - u q| ≤ M) (c : ℝ) :
    (u q - c)^2 ≤ 2*M^2 +
      2 * (∫ y in ball z r, (v y - c)^2 ∂μ) / ((r/8)^dim * Balls.unit μ) := by
  let := Balls.finite μ z r
  let := Balls.finite μ q (r/8)
  have hi : ball q (r/8) ⊆ ball z r := by
    intro y hy
    rw [mem_ball]
    linarith [dist_triangle y q z,mem_ball.mp hy]
  have h₁ := (hs.sub (memLp_const c)).integrable_sq
  have hm : (∫ _ in ball q (r/8), ((u q - c)^2 - 2*M^2) ∂μ) ≤
      ∫ y in ball q (r/8), 2 * (v y - c)^2 ∂μ := by
    apply integral_mono_ae (integrable_const _) ((h₁.mono_measure
      (Measure.restrict_mono hi le_rfl)).const_mul _)
    filter_upwards [ae_restrict_mem measurableSet_ball,
      ae_restrict_of_ae_restrict_of_subset hi he] with y hy hy'
    change (u q - c)^2 - 2*M^2 ≤ 2 * (v y - c)^2
    rw [hy']
    have ht := pow_le_pow_left₀ (abs_nonneg _) (hw y hy) 2
    rw [sq_abs] at ht
    linarith [sq_nonneg (u q + c - 2*u y)]
  rw [setIntegral_const,smul_eq_mul,integral_const_mul,volume_formula μ q (by positivity)] at hm
  have ht : (∫ y in ball q (r/8), (v y - c)^2 ∂μ) ≤ ∫ y in ball z r, (v y - c)^2 ∂μ :=
    setIntegral_mono_set h₁ (Eventually.of_forall fun _ => sq_nonneg _) hi.eventuallySubset
  rw [← sub_le_iff_le_add',le_div_iff₀ (mul_pos (by positivity) (unit_pos μ)),mul_comm]
  linarith

end NonLocalLib.Application.G8.WeightedEq
