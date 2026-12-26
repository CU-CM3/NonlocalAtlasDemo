module

public import NonLocalLib.Application.E5HarmonicResults
public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# E5 · Physical gradient of a compact tensor

Each component is an actual real L² function of (x,y) with y positive.
The physical scalar product is the vertical term plus the sum of the
horizontal terms in an orthonormal basis.
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.E5Physical
open MeasureTheory Filter Topology Real Set
open E6Mild E6MildTests E6StepMoment E5Tests
open NonLocalLib.Kernel ImplicitFlow ContractiveExtension
open scoped NNReal ENNReal RealInnerProductSpace

open E5Harmonic

open E6Continue E6Continue.Spectral E6TimePairing Module FourierTransform
open scoped ContDiff ComplexConjugate

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]
    {m a b r s : ℝ} {φ ψ : E → ℝ} {ξ z : E}
    {f g : State E} {U V : ℝ≥0 → State E}
    {J : Resolver (volume : Measure E)} {T : Flow (bounded (volume : Measure E))}


abbrev Scalar (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] :=
  Lp ℝ 2 (cylinder E)

abbrev Field (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] :=
  WithLp 2 (Scalar E × PiLp 2 (fun _ : Fin (finrank ℝ E) => Scalar E))

variable {p q : ℝ → ℝ}

def factor (p : ℝ → ℝ) (φ : E → ℝ) (z : E × ℝ) := φ z.1 * p z.2

theorem factor_mem (hp : MemLp p 2 vertical) (hu : MemLp φ 2 volume) :
    MemLp (factor p φ) 2 (cylinder E) := by
  have hm : AEStronglyMeasurable (factor p φ) (cylinder E) :=
    hu.aestronglyMeasurable.comp_fst.mul hp.aestronglyMeasurable.comp_snd
  rw [memLp_two_iff_integrable_sq_norm hm]
  have h₁ := (memLp_two_iff_integrable_sq_norm hu.aestronglyMeasurable).mp hu
  have h₂ := (memLp_two_iff_integrable_sq_norm hp.aestronglyMeasurable).mp hp
  simpa only [factor,norm_mul,mul_pow] using h₁.mul_prod h₂

def part (hp : MemLp p 2 vertical) (hu : MemLp φ 2 volume) : Scalar E :=
  (factor_mem hp hu).toLp _

theorem parts (hp : MemLp p 2 vertical) (hu : MemLp φ 2 volume)
    (hq : MemLp q 2 vertical) (hv : MemLp ψ 2 volume) :
    ⟪part hp hu,part hq hv⟫ = (∫ y, p y * q y ∂vertical) * (∫ x, φ x * ψ x) := by
  rw [L2.inner_def,mul_comm,← integral_prod_mul]
  apply integral_congr_ae
  filter_upwards [(factor_mem hp hu).coeFn_toLp,(factor_mem hq hv).coeFn_toLp] with z hu' hv'
  rw [part,part,hu',hv',Real.inner_apply]
  unfold factor
  ring

def axis (u : tests E) (i : Fin (finrank ℝ E)) (x : E) :=
  fderiv ℝ u.val x (stdOrthonormalBasis ℝ E i)

theorem axis_mem (u : tests E) (i : Fin (finrank ℝ E)) : MemLp (axis u i) 2 volume := by
  have hc : Continuous (axis u i) :=
    (u.property.1.continuous_fderiv (by norm_num)).clm_apply continuous_const
  exact hc.memLp_of_hasCompactSupport (u.property.2.fderiv_apply ℝ (stdOrthonormalBasis ℝ E i))

def gradient (p : Height) (u : tests E) : Field E :=
  WithLp.toLp 2
    (part (p.smooth.continuous_deriv le_rfl |>.memLp_of_hasCompactSupport p.compact.deriv)
       (u.property.1.continuous.memLp_of_hasCompactSupport u.property.2),
     WithLp.toLp 2 (fun i => part
       (p.smooth.continuous.memLp_of_hasCompactSupport p.compact) (axis_mem u i)))

theorem gradient_pair (p q : Height) (u v : tests E) :
    ⟪gradient p u,gradient q v⟫ =
      (∫ y, deriv p.val y * deriv q.val y ∂vertical) * (∫ x, u.val x * v.val x) +
      (∫ y, p.val y * q.val y ∂vertical) *
        ∑ i, ∫ x, axis u i x * axis v i x := by
  simp only [gradient,WithLp.prod_inner_apply,PiLp.inner_apply,parts,Finset.mul_sum]

#print axioms gradient_pair

end NonLocalLib.Application.E5Physical
