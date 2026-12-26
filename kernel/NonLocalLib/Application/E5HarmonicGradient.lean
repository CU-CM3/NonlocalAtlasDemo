module

public import NonLocalLib.Application.E5HarmonicParseval
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# E5 · The horizontal gradient in physical coordinates

Expand against any finite real orthonormal basis and apply Plancherel
to each actual directional derivative.
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.E5Harmonic
open MeasureTheory Filter Topology Real Set
open E6Mild E6MildTests E6StepMoment E5Tests
open NonLocalLib.Kernel ImplicitFlow ContractiveExtension
open scoped NNReal ENNReal RealInnerProductSpace


open E6Continue E6Continue.Spectral E6TimePairing Module FourierTransform
open scoped ContDiff ComplexConjugate

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]
    {m a b r s : ℝ} {φ ψ : E → ℝ} {ξ z : E}
    {f g : State E} {U V : ℝ≥0 → State E}
    {J : Resolver (volume : Measure E)} {T : Flow (bounded (volume : Measure E))}

open LineDeriv

theorem turn (x y : ℂ) : ⟪Complex.I * x,Complex.I * y⟫ = ⟪x,y⟫ := by
  have h : ∀ z t : ℂ, ⟪z,t⟫ = (t * conj z).re := fun z t => real_inner_eq_re_inner ℂ z t
  rw [h,h,map_mul,Complex.conj_I,show Complex.I*y*(-Complex.I*conj x) =
    -(Complex.I*Complex.I)*(y*conj x) by ring,Complex.I_mul_I,neg_neg,one_mul]

def direction (u v : tests E) (w ξ : E) :=
  ⟪(𝓕 (∂_{w} (packet u))) ξ,(𝓕 (∂_{w} (packet v))) ξ⟫

theorem direction_int (u v : tests E) (w : E) : Integrable (direction u v w) :=
  schwartz_int _ _

theorem direction_eq (u v : tests E) (w : E) :
    (∫ ξ, direction u v w ξ) = ∫ x, fderiv ℝ u.val x w * fderiv ℝ v.val x w := by
  unfold direction
  rw [real_parseval]
  apply integral_congr_ae
  exact Eventually.of_forall fun x => by
    simp only [packet_derivative,coe_inner]

variable {ι : Type*} [Fintype ι]

theorem directions (u v : tests E) (e : OrthonormalBasis ι ℝ E) (ξ : E) :
    rate ξ ^ 2 * ⟪spectrum u ξ,spectrum v ξ⟫ = ∑ i, direction u v (e i) ξ := by
  simp only [direction,mode_derivative,real_inner_smul_left,real_inner_smul_right,turn]
  unfold rate
  rw [mul_pow,← e.sum_sq_inner_left,Finset.mul_sum,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i _
  ring

theorem gradient (u v : tests E) (e : OrthonormalBasis ι ℝ E) :
    Integrable (fun ξ => rate ξ ^ 2 * ⟪spectrum u ξ,spectrum v ξ⟫) ∧
    (∫ ξ, rate ξ ^ 2 * ⟪spectrum u ξ,spectrum v ξ⟫) =
      ∑ i, ∫ x, fderiv ℝ u.val x (e i) * fderiv ℝ v.val x (e i) := by
  simp_rw [directions u v e]
  refine ⟨integrable_finsetSum _ (fun i _ => direction_int u v (e i)),?_⟩
  rw [integral_finsetSum _ (fun i _ => direction_int u v (e i))]
  exact Finset.sum_congr rfl fun i _ => direction_eq u v (e i)

end NonLocalLib.Application.E5Harmonic
