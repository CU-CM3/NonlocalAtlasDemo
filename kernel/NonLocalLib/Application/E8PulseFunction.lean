module

public import NonLocalLib.Application.E8PathsEvolution
public import NonLocalLib.Application.B8JumpSigns
public import Mathlib.Analysis.SpecialFunctions.Arsinh
public import NonLocalLib.Application.E8PulseSeparation
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# E8 · The smooth signed law and admissible changes of pressure
-/

@[expose] public section
noncomputable section

namespace NonLocalLib.Application.E8.Pulse

open MeasureTheory Filter Topology Metric Set
open scoped ENNReal NNReal RealInnerProductSpace Classical

open NonLocalLib.Kernel NonLocalLib.Kernel.JumpForm NonLocalLib.Kernel.MintyStep
open NonLocalLib.Application.B8.Jump NonLocalLib.Application.B7.Flow

variable {α c M T r : ℝ}

variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
    {J : X →L[ℝ] H}

open NonLocalLib.Application.E8.Boundary (clip clip_bound clip_eq clip_lip)
open Real (sinh arsinh)
variable {k : ℕ} {a b : ℝ}

variable {x y p q : X} {u w : ℝ → X} {g f : H}

def Allowed (φ : ℝ → ℝ) :=
  (∀ n : ℕ, ContDiff ℝ n φ) ∧ (∀ x, 0 < deriv φ x) ∧ StrictMono φ ∧
    φ 0 = 0 ∧ Tendsto φ atTop atTop ∧ Tendsto φ atBot atBot

theorem allowed : Allowed arsinh := by
  refine ⟨fun _ => Real.contDiff_arsinh,?_,Real.arsinh_strictMono,Real.arsinh_zero,?_,?_⟩
  · intro x
    rw [(Real.hasDerivAt_arsinh x).deriv]
    positivity
  · apply Filter.tendsto_atTop.2
    intro b
    filter_upwards [eventually_ge_atTop (sinh b)] with y hy
    exact (Real.arsinh_sinh b).symm.trans_le (Real.arsinh_le_arsinh.mpr hy)
  · apply Filter.tendsto_atBot.2
    intro b
    filter_upwards [eventually_le_atBot (sinh b)] with y hy
    exact (Real.arsinh_le_arsinh.mpr hy).trans_eq (Real.arsinh_sinh b)

theorem law_one : LipschitzWith 1 arsinh := by
  apply lipschitzWith_of_nnNorm_deriv_le Real.differentiable_arsinh
  intro x
  rw [← NNReal.coe_le_coe,coe_nnNorm,NNReal.coe_one,(Real.hasDerivAt_arsinh x).deriv,
    Real.norm_of_nonneg (by positivity)]
  exact inv_le_one_of_one_le₀ (Real.one_le_sqrt.mpr (by linarith [sq_nonneg x]))

def transform (g : H) : H := law_one.compLp Real.arsinh_zero g

theorem transform_ae (g : H) :
    ∀ᵐ t ∂(volume : Measure ℝ), transform g t = arsinh (g t) :=
  law_one.coeFn_compLp Real.arsinh_zero g

theorem transform_mem (hc : 0 < c) (hg : g ∈ V α c) : transform g ∈ V α c := by
  constructor
  · filter_upwards [hg.1,transform_ae g] with t ht he h
    rw [he,ht h,Real.arsinh_zero]
  have hm := (Lp.stronglyMeasurable (transform g)).measurable
  have hi : Measurable (integrand (kernel α c) (transform g)) :=
    (((hm.comp measurable_fst).sub (hm.comp measurable_snd)).pow_const (2:ℕ)).mul (measurable α c)
  apply hg.2.mono' hi.aestronglyMeasurable
  filter_upwards [JumpSpace.endpoints (transform_ae g)] with z hz
  simp only [integrand,hz.1,hz.2]
  rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (nonneg _ hc _))]
  apply mul_le_mul_of_nonneg_right _ (nonneg _ hc z)
  have ha := law_one.norm_sub_le (g z.1) (g z.2)
  simp only [NNReal.coe_one,one_mul,Real.norm_eq_abs] at ha
  simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) ha 2

end NonLocalLib.Application.E8.Pulse
