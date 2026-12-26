module

public import NonLocalLib.Application.E6LayerClosure
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# E6 · The energy trace and the harmonic lifting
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

theorem coefficients {x y : Fiber} {a : ℝ} (h : inner ℂ x y = (a:ℂ)) (z w : ℂ) :
    ⟪z • x,w • y⟫ = a * ⟪z,w⟫ := by
  rw [Column.re_inner,inner_smul_left,inner_smul_right,h,
    show ⟪z,w⟫ = (w * conj z).re from real_inner_eq_re_inner ℂ _ _,
    show conj z * (w*(a:ℂ)) = (a:ℂ)*(w*conj z) by ring,Complex.mul_re,Complex.ofReal_im,zero_mul,sub_zero,Complex.ofReal_re]

theorem lift_rep (W : Sobolev E hσ) :
    ⇑(lift E hσ W) =ᵐ[volume] fun ξ => W.val ξ • Column.unit hσ :=
  amplify_rep _ _

theorem energy (V W : Sobolev E hσ) :
    ⟪lift E hσ V,lift E hσ W⟫ = Column.cost hσ * ⟪V,W⟫ := by
  change _ = Column.cost hσ * ⟪V.val,W.val⟫
  rw [L2.inner_def,L2.inner_def,← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [lift_rep V,lift_rep W] with ξ hV hW
  rw [hV,hW]
  apply coefficients
  rw [inner_self_eq_norm_sq_to_K]
  change ((‖Column.unit hσ‖:ℝ):ℂ)^2 = _
  rw [← Complex.ofReal_pow,Column.unit_norm]

theorem lift_sq (W : Sobolev E hσ) : ‖lift E hσ W‖^2 = Column.cost hσ * ‖W‖^2 := by
  rw [← real_inner_self_eq_norm_sq,energy,real_inner_self_eq_norm_sq]

def traceTest (hσ : σ ∈ Ioo (0:ℝ) 2) (f : tests E) : Sobolev E hσ :=
  bridge E hσ (jumpTest E hσ f)

def Trace (H : Space E) (W : Sobolev E hσ) :=
  ∀ V : Sobolev E hσ, ⟪lift E hσ V,H⟫ = Column.cost hσ * ⟪V,W⟫

theorem mode_trace (hσ : σ ∈ Ioo (0:ℝ) 2) (p : Height) (f : tests E) :
    Trace (mode hσ p f) (p.val 0 • traceTest hσ f) := by
  intro V
  rw [real_inner_smul_right V (traceTest hσ f) _]
  change _ = _ * (_ * ⟪V.val,(traceTest hσ f).val⟫)
  rw [L2.inner_def,L2.inner_def,← integral_const_mul,← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [lift_rep V,rep hσ p f,multiplier hσ f,Measure.ae_ne volume (0:E)]
    with ξ hv hp hf hξ
  unfold traceTest
  rw [hv,hp,hf,probe,coefficients (unit_voice hσ p (positive hξ)),weighted,real_inner_smul_right]
  unfold E5Harmonic.rate E5Harmonic.spectrum
  ring

#print axioms energy
#print axioms mode_trace

end Layer

end NonLocalLib.Application.E6Continue
