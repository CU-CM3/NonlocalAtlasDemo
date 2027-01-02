module

public import NonLocalLib.Application.P4NavierEntries
public import NonLocalLib.Kernel.RadialWeak
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# P4 · Identification of dilatation and its adjoint

The trace contracts the actual position differences against the
reference bond. Its denominator is φ. This is the second form in (18).
-/

@[expose] public section
noncomputable section

namespace NonLocalLib.Application.P4.Navier

open MeasureTheory Filter Topology Metric Set
open scoped ENNReal NNReal RealInnerProductSpace Classical

open NonLocalLib.Kernel.Isotropic NonLocalLib.Kernel.Longitudinal
open NonLocalLib.Kernel.RadialDerivative NonLocalLib.Application.P4.Body
open MeasureTheory FourierTransform TemperedDistribution Module
open scoped SchwartzMap LineDeriv

def traceIntegrand (b : Basis) (w : ℝ → ℝ) (u : Field) (x z : V) : ℂ :=
  ((w ‖z‖ / phi w : ℝ) : ℂ) *
    ∑ i, (⟪b i,z⟫ : ℂ) * (physical (u i) (x+z) - physical (u i) x)

def traceValue (b : Basis) (w : ℝ → ℝ) (u : Field) (x : V) :=
  ∫ z, traceIntegrand b w u x z

variable {w : ℝ → ℝ} {δ : ℝ}

theorem trace_formula (h : Good δ w) (b : Basis) (u : Field) :
    (∀ᵐ x, Integrable (traceIntegrand b w u x)) ∧
    ⇑(𝓕⁻ (dilation b w u) : Data V) =ᵐ[volume] traceValue b w u := by
  let f := fun i => edge (kernel w) (b i) (physical (u i))
  have he (x : V) : traceIntegrand b w u x = fun z => ∑ i, f i z x := by
    funext z
    rw [traceIntegrand,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [← mul_assoc,← Complex.ofReal_mul]
    rfl
  have hi : ∀ᵐ x, ∀ i, Integrable (fun z => f i z x) :=
    ae_all_iff.mpr fun i => row_integrable_ae h.normalized (b.orthonormal.1 i) (u i)
  constructor
  · filter_upwards [hi] with x hx
    rw [he]
    exact integrable_finsetSum _ fun i _ => hx i
  rw [dilation,NonLocalLib.Kernel.RadialDerivative.div,fourierInv_sum]
  refine (Lp.coeFn_finsetSum _ _).trans ?_
  filter_upwards [hi,ae_all_iff.mpr fun i =>
      integral_component_ae h.normalized (b.orthonormal.1 i) (u i)] with x hx ha
  rw [Finset.sum_apply,traceValue,he,integral_finsetSum _ (fun i _ => hx i)]
  exact Finset.sum_congr rfl fun i _ => ha i

theorem bulk_action (h : Good δ w) (b : Basis) (κ η : ℝ) (u v : Field) :
    Integrable (fun x => inner ℂ (traceValue b w v x) (traceValue b w u x)) ∧
    (∑ i, inner ℂ (v i) (bulk b κ η w u i)) =
      -((pressure κ η w : ℂ) * ∫ x, inner ℂ (traceValue b w v x) (traceValue b w u x)) := by
  have he : (fun x => inner ℂ ((𝓕⁻ (dilation b w v) : Data V) x)
      ((𝓕⁻ (dilation b w u) : Data V) x)) =ᵐ[volume]
        fun x => inner ℂ (traceValue b w v x) (traceValue b w u x) := by
    filter_upwards [(trace_formula h b v).2,(trace_formula h b u).2] with x hv hu
    rw [hv,hu]
  refine ⟨(L2.integrable_inner ..).congr he,?_⟩
  rw [← integral_congr_ae he,← L2.inner_def,Weak.inner_inv]
  have hp := div_pair h.normalized b v (dilation b w u)
  rw [show dilation b w v = NonLocalLib.Kernel.RadialDerivative.div (axes b (kernel w)) v
    from rfl,hp,Finset.mul_sum,← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [inner_neg_right,mul_neg,neg_neg,bulk,inner_smul_right]
  rfl

end NonLocalLib.Application.P4.Navier
