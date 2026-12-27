module

public import NonLocalLib.Application.E6ChamberFlow
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Power tests by integration of nonnegative levels
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.E6Cylinder.Trajectories
open MeasureTheory Filter Topology Set Metric
open Real
open scoped ENNReal NNReal Classical BigOperators

open E5Harmonic E6Continue E6Continue.Spectral E5Physical Module
open NonLocalLib.Kernel ImplicitFlow ContractiveExtension E6StepMoment
open scoped RealInnerProductSpace ContDiff Gradient

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [Nontrivial E]
    {Ω : Set E} {σ m h c r B δ : ℝ} {hσ : σ ∈ Ioo (0:ℝ) 2}
    {u v : Space E → ℝ} {f g w : E → ℝ}
    {P Q : Bulk (volume : Measure E)} {A D : Layer.Dir E hσ}
    {W : Sobolev E hσ} {hb : Bornology.IsBounded Ω}
local notation "ν₀" => volume.restrict Ω


local notation "everywhere" => (univ : Set E)
variable {b : ℝ} {a : tests Ω}
local notation "𝕌" => (volume : Measure E)
open SignTest

variable {U : chamber (volume : Measure E) Ω hσ}

open E6Mild E6MildTests E5Tests OrderGap
open E6Continue.Clock (mu mu_pos)
variable {X Y : Lp ℝ 1 (volume : Measure E)} {G : Energy (bond E σ)}

open E6StepIteration E6StepRows E6EulerGrid E6EulerContinuity
variable {J : Resolver (volume.restrict Ω)} {K : Resolver (volume : Measure E)}
  {Z : ℝ → bounded (volume.restrict Ω) → chamber volume Ω hσ}
  {T : ℝ≥0 → bounded (volume.restrict Ω) → bounded (volume.restrict Ω)}
  {p : ℝ} {t s : ℝ≥0}

variable {R : Flow (bounded (volume.restrict Ω))} {x y : Lp ℝ 1 (volume.restrict Ω)}

variable {M : Type*} [MeasurableSpace M] {ν₁ : Measure M} [SFinite ν₁]
    {d v : M → ℝ}

theorem layer_test (hd : Integrable d ν₁) (hv : Measurable v)
    (hB : ∀ᵐ x ∂ν₁, v x ∈ Icc 0 B)
    (he : ∀ t > (0:ℝ), (∫ x, (if t < v x then d x else 0) ∂ν₁) ≤ 0) :
    Integrable (fun x => d x * v x) ν₁ ∧ (∫ x, d x * v x ∂ν₁) ≤ 0 := by
  let μ := volume.restrict (Ioo 0 B)
  let _ : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr measure_Ioo_lt_top.ne
  let F := fun x t => if t < v x then d x else 0
  have hi : Integrable (Function.uncurry F) (ν₁.prod μ) := by
    have hm : MeasurableSet {z : M × ℝ | z.2 < v z.1} :=
      measurableSet_lt measurable_snd (hv.comp measurable_fst)
    exact (hd.comp_fst μ).indicator hm
  have hx : (fun x => ∫ t, F x t ∂μ) =ᵐ[ν₁] (fun x => d x * v x) := by
    filter_upwards [hB] with x hx
    have he' : F x = (Iio (v x)).indicator (fun _ => d x) := by
      funext t
      simp only [Set.indicator,mem_Iio,F]
    rw [he',integral_indicator measurableSet_Iio,show μ = volume.restrict (Ioo 0 B) from rfl,
      Measure.restrict_restrict measurableSet_Iio]
    have hs : Iio (v x) ∩ Ioo 0 B = Ioo 0 (v x) :=
      Set.ext fun t => ⟨fun h => ⟨h.2.1,h.1⟩,fun h => ⟨h.2,h.1,h.2.trans_le hx.2⟩⟩
    rw [hs,setIntegral_const,Real.volume_real_Ioo,sub_zero,max_eq_left hx.1,smul_eq_mul,
      mul_comm]
  refine ⟨hi.integral_prod_left.congr hx,?_⟩
  rw [← integral_congr_ae hx,integral_integral_swap hi]
  apply integral_nonpos_of_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
  exact he t ht.1

end NonLocalLib.Application.E6Cylinder.Trajectories
