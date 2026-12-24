module

public import NonLocalLib.Application.C7Graph
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# C7 · Comparison-kernel estimates

Factor the antisymmetric term into two bounded maps to an ordinary
real L² pair space. The constants C,D are the square roots of A₁,A₂.
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.C7Comparison
open MeasureTheory Set Filter NonLocalLib.Application.C7Graph
open scoped RealInnerProductSpace ENNReal

variable {A : Type*} [MeasurableSpace A] {μ : Measure A}

private theorem norm_integral {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (f : Lp V 2 μ) :
    (∫⁻ x, ENNReal.ofReal (‖f x‖^2) ∂μ) = ENNReal.ofReal (‖f‖^2) := by
  rw [← ofReal_integral_eq_lintegral_ofReal
    ((memLp_two_iff_integrable_sq_norm (Lp.memLp f).aestronglyMeasurable).mp (Lp.memLp f))
    (Eventually.of_forall (fun _ => sq_nonneg _)), ← real_inner_self_eq_norm_sq,
    L2.inner_def]
  simp only [real_inner_self_eq_norm_sq]

theorem to_pair {f : A → ℝ} {C : ℝ} (hf : AEStronglyMeasurable f μ)
    (hc : 0 ≤ C) (h : (∫⁻ a, ENNReal.ofReal (f a ^ 2) ∂μ) ≤ ENNReal.ofReal (C^2)) :
    ∃ g : Lp ℝ 2 μ, ⇑g =ᵐ[μ] f ∧ ‖g‖ ≤ C := by
  have h2 : MemLp f 2 μ := by
    rw [memLp_two_iff_integrable_sq hf]
    refine ⟨hf.pow _, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (Eventually.of_forall (fun x => sq_nonneg (f x)))]
    exact h.trans_lt ENNReal.ofReal_lt_top
  let g := h2.toLp f
  have hg : ⇑g =ᵐ[μ] f := h2.coeFn_toLp
  refine ⟨g,hg,?_⟩
  have hk : ENNReal.ofReal (‖g‖^2) ≤ ENNReal.ofReal (C^2) := by
    rw [← norm_integral]
    refine le_trans (le_of_eq (lintegral_congr_ae ?_)) h
    filter_upwards [hg] with x hx
    simp [hx]
  exact le_of_sq_le_sq ((ENNReal.ofReal_le_ofReal_iff (sq_nonneg _)).mp hk) hc

variable {E V : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    [MeasurableSpace V] [BorelSpace V] {d : Data E V} {C D : ℝ}

local notation "ν" => Measure.prod (volume : Measure E) (volume : Measure E)
local notation "X" => Lp V 2 (volume : Measure E)
local notation "Y" => Lp ℝ 2 (Measure.prod (volume : Measure E) (volume : Measure E))

def ratio (d : Data E V) (z : E × E) := d.a z / Real.sqrt (d.t z)

def test (d : Data E V) (u : E → V) (z : E × E) :=
  ratio d z * ⟪u z.1,d.e z⟫

structure Comparison (d : Data E V) (C D : ℝ) : Prop where
  pos₁ : 0 ≤ C
  pos₂ : 0 ≤ D
  mt : Measurable d.t
  ma : Measurable d.a
  me : Measurable d.e
  unit : ∀ z, ‖d.e z‖ ≤ 1
  positive : ∀ z, 0 ≤ d.t z
  compatible : ∀ᵐ z ∂ν, d.t z = 0 → d.a z = 0
  first : ∀ u : d.space,
    (∫⁻ z, ENNReal.ofReal (d.grad d.t (d.state u) z ^ 2) ∂ν) ≤ ENNReal.ofReal ((C*‖u‖)^2)
  second : ∀ᵐ x ∂volume,
    (∫⁻ y, ENNReal.ofReal (ratio d (x,y)^2)) ≤ ENNReal.ofReal (D^2)

namespace Comparison

theorem mapped (h : Comparison d C D) (u : X) :
    ∃ f : Y, ⇑f =ᵐ[ν] test d u ∧ ‖f‖ ≤ D * ‖u‖ := by
  have mt := h.mt
  have ma := h.ma
  have me := h.me
  have mu : Measurable (⇑u : E → V) := (Lp.stronglyMeasurable u).measurable
  have hm : Measurable (test d u) := by unfold test ratio; fun_prop
  refine to_pair hm.aestronglyMeasurable (mul_nonneg h.pos₂ (norm_nonneg _)) ?_
  rw [lintegral_prod _ (by fun_prop), mul_pow, ENNReal.ofReal_mul (sq_nonneg _),
    ← norm_integral, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  apply lintegral_mono_ae
  filter_upwards [h.second] with x hx
  refine le_trans ?_ (mul_le_mul_left hx _)
  rw [← lintegral_mul_const' _ _ ENNReal.ofReal_ne_top]
  apply lintegral_mono
  intro y
  simp only [test]
  rw [mul_pow, ← ENNReal.ofReal_mul (sq_nonneg _)]
  refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left ?_ (sq_nonneg _))
  apply sq_le_sq.mpr
  rw [abs_of_nonneg (norm_nonneg _)]
  exact (abs_real_inner_le_norm _ _).trans (mul_le_of_le_one_right (norm_nonneg _) (h.unit _))

theorem weighted (h : Comparison d C D) (u : d.space) :
    ∃ f : Y, ⇑f =ᵐ[ν] d.grad d.t (d.state u) ∧ ‖f‖ ≤ C * ‖u‖ := by
  have mt := h.mt
  have me := h.me
  have mu : Measurable (⇑(d.state u) : E → V) := (Lp.stronglyMeasurable _).measurable
  refine to_pair ?_ (mul_nonneg h.pos₁ (norm_nonneg _)) (h.first u)
  unfold Data.grad Data.inc
  fun_prop

end Comparison

end NonLocalLib.Application.C7Comparison
