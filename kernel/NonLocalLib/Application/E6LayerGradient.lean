module

public import NonLocalLib.Application.E6LayerTrace
public import NonLocalLib.Application.E5PhysicalCoordinates
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# E6 · The actual weighted gradient pairing for separated fields
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.E6Continue
open MeasureTheory Filter Topology Real Set
open E6Mild E6MildTests E6StepMoment E5Tests
open NonLocalLib.Kernel ImplicitFlow ContractiveExtension
open scoped NNReal ENNReal RealInnerProductSpace

namespace Layer

open E5Harmonic Column Spectral Module FourierTransform
open scoped ContDiff ComplexConjugate

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] [Nontrivial E]
    {σ a b : ℝ} {hσ : σ ∈ Ioo (0:ℝ) 2} {p q : Height} {ξ : E}

open E5Physical

def weightedPart (σ : ℝ) (u : ℝ → ℝ) (y : ℝ) := weight σ y * u y

theorem weighted_mem (hσ : σ ∈ Ioo (0:ℝ) 2) {u : ℝ → ℝ} (hu : Continuous u)
    (hk : HasCompactSupport u) : MemLp (weightedPart σ u) 2 vertical := by
  have h := (slot_mem hσ hu hk).continuousLinearMap_comp Complex.reCLM
  exact h

theorem weighted_pair (_hσ : σ ∈ Ioo (0:ℝ) 2) (u v : ℝ → ℝ) :
    (∫ y, weightedPart σ u y * weightedPart σ v y ∂vertical) = moment σ u v := by
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
  have h : weight σ y * weight σ y = y^(1-σ) :=
    Real.mul_self_sqrt (Real.rpow_nonneg (le_of_lt hy) _)
  unfold weightedPart
  rw [← h]
  ring

/-- The components are y^((1-σ)/2) times the vertical and horizontal
partial derivatives, in physical variables (x,y). -/
def gradient (hσ : σ ∈ Ioo (0:ℝ) 2) (p : Height) (u : tests E) : E5Physical.Field E :=
  WithLp.toLp 2
    (part (weighted_mem hσ (p.smooth.continuous_deriv le_rfl) p.compact.deriv)
       (u.property.1.continuous.memLp_of_hasCompactSupport u.property.2),
     WithLp.toLp 2 (fun i => part
       (weighted_mem hσ p.smooth.continuous p.compact) (axis_mem u i)))

omit [Nontrivial E] in
theorem gradient_pair (hσ : σ ∈ Ioo (0:ℝ) 2) (p q : Height) (u v : tests E) :
    ⟪gradient hσ p u,gradient hσ q v⟫ =
      moment σ (deriv p.val) (deriv q.val) * (∫ x, u.val x * v.val x) +
      moment σ p.val q.val * ∑ i, ∫ x, axis u i x * axis v i x := by
  simp only [gradient,WithLp.prod_inner_apply,PiLp.inner_apply,parts,weighted_pair hσ,Finset.mul_sum]

theorem parseval (hσ : σ ∈ Ioo (0:ℝ) 2) (p q : Height) (u v : tests E) :
    ⟪gradient hσ p u,gradient hσ q v⟫ = ⟪mode hσ p u,mode hσ q v⟫ := by
  let X := fun ξ => ⟪spectrum u ξ,spectrum v ξ⟫
  let A := moment σ (deriv p.val) (deriv q.val)
  let B := moment σ p.val q.val
  have hi : Integrable X := by
    unfold X
    rw [spectrum_eq,spectrum_eq]
    exact schwartz_int _ _
  obtain ⟨h₁,hg⟩ := E5Harmonic.gradient u v (stdOrthonormalBasis ℝ E)
  rw [gradient_pair]
  unfold axis
  rw [← hg,← horizontal u v,L2.inner_def]
  rw [← integral_const_mul,← integral_const_mul,← integral_add (hi.const_mul A) (h₁.const_mul B)]
  apply integral_congr_ae
  filter_upwards [rep hσ p u,rep hσ q v,Measure.ae_ne volume (0:E)] with ξ hu hv hξ
  rw [hu,hv,probe,probe,coefficients (rescale hσ p q (positive hξ))]
  unfold A B X
  ring

#print axioms parseval

end Layer

end NonLocalLib.Application.E6Continue
