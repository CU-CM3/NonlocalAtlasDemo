module

public import NonLocalLib.Application.E6CylinderEvolution
public import NonLocalLib.Application.E6JetsSmooth
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Equal energies in vector and component coordinates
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

def slot (i : Jets.Label E) (x : Space E) := ⟪x,WithLp.toLp 2 (Jets.basis E i)⟫

omit [MeasurableSpace E] [BorelSpace E] [Nontrivial E] in
theorem split_inner (x y : Space E) :
    ⟪x,y⟫ = slot none x * slot none y +
      ∑ i, slot (some i) x * slot (some i) y := by
  simp only [slot,WithLp.prod_inner_apply,Jets.basis,inner_zero_right,
    zero_add,add_zero,Real.inner_apply,mul_one]
  rw [add_comm]
  congr 1
  · rw [← (stdOrthonormalBasis ℝ E).sum_inner_mul_inner x.ofLp.1 y.ofLp.1]
    exact Finset.sum_congr rfl fun i _ => by rw [real_inner_comm y.ofLp.1]

def Match (P : Bulk (volume : Measure E)) (A : Layer.Dir E hσ) :=
  ∀ i, ⇑(Jets.read i A.val) =ᵐ[cylinder E] fun z => slot i (P z)

omit [MeasurableSpace E] [BorelSpace E] [Nontrivial E] in
theorem coords {u : Space E → ℝ} (hu : Core Ω u) (z b : E × ℝ) :
    Jets.physical σ (u ∘ WithLp.toLp 2) b z =
      ⟪field σ u z,WithLp.toLp 2 b⟫ := by
  let e := (WithLp.prodContinuousLinearEquiv 2 ℝ E ℝ).symm
  have h := ((hu.diff (e z)).hasGradientAt.hasFDerivAt.comp z
    e.toContinuousLinearMap.hasFDerivAt).fderiv
  unfold Jets.physical field
  rw [real_inner_smul_left]
  congr 1
  exact congrArg (fun L : E × ℝ →L[ℝ] ℝ => L b) h

omit [Nontrivial E] in
theorem match_of_core (hu : Core Ω u)
    (ha : Jets.Gradient hσ (u ∘ WithLp.toLp 2) A) :
    Match (lift volume hσ hu) A := by
  intro i
  filter_upwards [ha i,lift_ae (μ := volume) hσ hu] with z hx hy
  rw [hx,hy,coords hu]
  rfl

end NonLocalLib.Application.E6Cylinder.Trajectories
