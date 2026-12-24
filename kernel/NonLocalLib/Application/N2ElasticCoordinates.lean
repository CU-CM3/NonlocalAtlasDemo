module

public import NonLocalLib.Application.N2ElasticRestriction
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section

open NonLocalLib.Kernel MeasureTheory Filter Set Topology Module Metric
open scoped RealInnerProductSpace ContDiff NNReal Classical

namespace NonLocalLib.Application.N2
open Isotropic BondScale SourceForm

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [Nontrivial E] [MeasurableSpace E] [BorelSpace E]
    {Ω : Set E} {k : ℝ → ℝ} {δ : ℝ} {u v : E → ℝ}

local notation "X" => Lp ℝ 2 (volume : Measure E)

namespace Elastic

local notation "I" => Fin (finrank ℝ E)

variable {r : ℝ}

omit [Nontrivial E] in
section

/-- Signed relative elongation of an individual bond (x,y). -/
def extension (U : VectorField E) (x y : E) :=
  (∑ i, ⟪axis i,y-x⟫ * (U i y - U i x)) / ‖y-x‖ ^ 2

/-- Kernel times the squared length of the bond. -/
def weight (k : ℝ → ℝ) (r : ℝ) (x y : E) :=
  scaled (finrank ℝ E) k r ‖y-x‖ * ‖y-x‖ ^ 2

theorem extension_meas (U : VectorField E) :
    Measurable (Function.uncurry (extension U)) := by
  refine Measurable.div (Finset.measurable_fun_sum _ fun i _ => ?_)
    ((measurable_snd.sub measurable_fst).norm.pow_const (2:ℕ))
  have m := (Lp.stronglyMeasurable (U i)).measurable
  have c : Continuous (fun t : E × E => ⟪axis i,t.2-t.1⟫) :=
    continuous_const.inner (𝕜:=ℝ) (continuous_snd.sub continuous_fst)
  exact c.measurable.mul ((m.comp measurable_snd).sub (m.comp measurable_fst))

theorem weight_meas (p : Profile E k) (r : ℝ) :
    Measurable (Function.uncurry (weight k r : E → E → ℝ)) := by
  have m : Measurable (fun t : E × E => ‖t.2-t.1‖) :=
    (measurable_snd.sub measurable_fst).norm
  exact ((p.measurable.comp (m.div_const _)).div_const _).mul (m.pow_const (2:ℕ))

theorem project_value (U : VectorField E) (z : E) :
    ⇑(project U z) =ᵐ[volume] fun x => ∑ i, ⟪axis i,z⟫ * U i x := by
  filter_upwards [Lp.coeFn_finsetSum Finset.univ (fun i => ⟪axis i,z⟫ • U i),
    ae_all_iff.mpr (fun i => Lp.coeFn_smul ⟪axis i,z⟫ (U i))] with x a b
  rw [project,a,Finset.sum_apply]
  exact Finset.sum_congr rfl fun i _ => by rw [b,Pi.smul_apply,smul_eq_mul]

theorem strain_value (hr : 0 < r) (U : VectorField E) (z : E) :
    ⇑(strain U r z) =ᵐ[volume] fun x => extension U x (x + r • z) := by
  filter_upwards [Lp.coeFn_smul (r * ‖z‖ ^ 2)⁻¹ (mixed U r z z), mixed_ae U r z,
    project_value U z,
    (measurePreserving_add_right volume (r • z)).quasiMeasurePreserving.ae (project_value U z)]
    with x a b c d
  rw [strain,a,Pi.smul_apply,smul_eq_mul,b,c,d,extension,add_sub_cancel_left,norm_smul,
    Real.norm_of_nonneg hr.le]
  simp_rw [real_inner_smul_right,mul_assoc,mul_sub,Finset.sum_sub_distrib,← Finset.mul_sum]
  by_cases hz : z = 0
  · simp [hz]
  have nz : 0 < ‖z‖ := norm_pos_iff.mpr hz
  field_simp

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem translated_weight (hr : 0 < r) (k : ℝ → ℝ) (x z : E) :
    weight k r x (x+r • z) = (k ‖z‖ * ‖z‖ ^ 2) / r ^ finrank ℝ E := by
  rw [weight,scaled,add_sub_cancel_left,norm_smul,Real.norm_of_nonneg hr.le,
    mul_div_cancel_left₀ _ hr.ne',pow_add,mul_pow]
  field_simp

end

end Elastic

end NonLocalLib.Application.N2
