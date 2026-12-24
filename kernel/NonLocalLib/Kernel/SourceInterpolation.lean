module

public import NonLocalLib.Kernel.SourceLimit
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Interpolation errors in the physical volume norm

The bound uses the Lipschitz constant of the zero-extended error and
the physical second moment. The horizon never enters the constant.
-/

@[expose] public section

noncomputable section

open MeasureTheory Set Filter Topology Module Metric
open scoped Classical ContDiff

namespace NonLocalLib.Kernel.SourceForm

open BondScale Isotropic BondGraph

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {Ω : Set E} {v : E → ℝ} {k : ℝ → ℝ} {L δ a c : ℝ}

def moment (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] (k : ℝ → ℝ) (δ : ℝ) (z : E) :=
  scaled (finrank ℝ E) k δ ‖z‖ * ‖z‖ ^ 2

theorem moment_integral (p : Profile E k) (h : 0 < δ) :
    Integrable (moment E k δ) ∧ (∫ z, moment E k δ z) = finrank ℝ E := by
  let F (z : E) := k ‖z‖ * ‖z‖ ^ 2
  have eq (z : E) : moment E k δ z = F (δ⁻¹ • z) / δ ^ finrank ℝ E := by
    unfold moment scaled F
    rw [norm_smul, Real.norm_of_nonneg (inv_pos.mpr h).le,
      ← div_eq_inv_mul, div_pow, pow_add]
    ring
  have i : Integrable F := p.finite
  constructor
  · apply ((i.comp_smul (inv_ne_zero h.ne')).div_const (δ ^ finrank ℝ E)).congr
    exact Eventually.of_forall fun z => (eq z).symm
  · simp_rw [eq]
    rw [integral_div, Measure.integral_comp_inv_smul_of_nonneg volume F h.le, smul_eq_mul]
    change δ ^ finrank ℝ E * (∫ z, k ‖z‖ * ‖z‖ ^ 2) / δ ^ finrank ℝ E = _
    rw [p.normalized]
    field_simp

theorem lipschitz_error (finite : volume Ω ≠ ⊤)
    (p : Profile E k) (h : 0 < δ) (hv : Square v)
    (lip : ∀ x y, |v y - v x| ≤ L * ‖y - x‖) :
    Integrable (density Ω v k δ) ∧
    |exteriorEnergy Ω v k δ| ≤ volume.real Ω * L ^ 2 * finrank ℝ E := by
  have ms : Measurable (fun z : E => scaled (finrank ℝ E) k δ ‖z‖) :=
    (p.measurable.comp (measurable_norm.div_const _)).div_const _
  have mf : Measurable (fun p : E × E => (v (p.2 + p.1) - v p.2) ^ 2) :=
    ((hv.measurable.comp (measurable_snd.add measurable_fst)).sub
      (hv.measurable.comp measurable_snd)).pow_const _
  have m : Measurable (source Ω v) :=
    (mf.stronglyMeasurable.integral_prod_right (ν := volume.restrict Ω)).measurable
  have md : Measurable (density Ω v k δ) := ms.mul m
  have dom (z : E) : ‖density Ω v k δ z‖ ≤ volume.real Ω * L ^ 2 * moment E k δ z := by
    have bound : source Ω v z ≤ volume.real Ω * (L * ‖z‖) ^ 2 := by
      have base := hv.integrable MeasurableSet.univ z
      simp only [increment, mem_univ, and_self, ↓reduceIte] at base
      have big : IntegrableOn (fun _ : E => (L * ‖z‖) ^ 2) Ω := integrableOn_const finite
      have u := integral_mono base.integrableOn big (fun x =>
        show (v (x + z) - v x) ^ 2 ≤ (L * ‖z‖) ^ 2 from by
          have est := lip x (x + z)
          rw [add_sub_cancel_left] at est
          simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) est 2)
      rwa [setIntegral_const, smul_eq_mul] at u
    have nonneg : 0 ≤ source Ω v z := integral_nonneg (fun _ => sq_nonneg _)
    rw [density, Real.norm_of_nonneg (mul_nonneg (scaled_pos p h z) nonneg)]
    exact (mul_le_mul_of_nonneg_left bound (scaled_pos p h z)).trans_eq
      (by unfold moment; ring)
  obtain ⟨i, norm⟩ := moment_integral p h
  have upper := i.const_mul (volume.real Ω * L ^ 2)
  refine ⟨upper.mono' md.aestronglyMeasurable (Eventually.of_forall dom), ?_⟩
  rw [← Real.norm_eq_abs, exteriorEnergy]
  apply (norm_integral_le_of_norm_le upper (Eventually.of_forall dom)).trans
  rw [integral_const_mul, norm]

theorem volume_error (core : Core k a c) (s : MeasurableSet Ω) (finite : volume Ω ≠ ⊤)
    (p : Profile E k) (h : 0 < δ) (hv : Square v)
    (lip : ∀ x y, |v y - v x| ≤ L * ‖y - x‖) :
    |ballForm Ω v k δ| ≤ volume.real Ω * L ^ 2 * finrank ℝ E := by
  obtain ⟨i, b⟩ := lipschitz_error finite p h hv lip
  rwa [← exterior_eq_ballForm s hv core p.measurable p.cutoff h i]

end NonLocalLib.Kernel.SourceForm
