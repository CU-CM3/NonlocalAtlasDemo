module

public import NonLocalLib.Application.P4BondAction
public import NonLocalLib.Application.P4BulkAction
public import NonLocalLib.Application.P4NavierDistribution
public import NonLocalLib.Kernel.RadialPairing
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# P4 · Recovering the operator from its elastic form

The Sobolev pairing gives the negative of (18). Its Riesz coordinates
are uniquely determined by the physical form. For Schwartz probes the
same pairing is evaluation of the distribution on the conjugate test.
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

def pairing (v A : Field) := ∑ i, inner ℂ (v i) (A i)

def elasticForm (b : Basis) (κ η : ℝ) (w : ℝ → ℝ) (u v : Field) : ℂ :=
  (∫ z, bondDensity b η w u v z) + (pressure κ η w : ℂ) *
    ∫ x, inner ℂ (traceValue b w v x) (traceValue b w u x)

def FiniteForm (b : Basis) (η : ℝ) (w : ℝ → ℝ) (u v : Field) : Prop :=
  (∀ z, Integrable (fun x => inner ℂ (extension b v z x) (extension b u z x))) ∧
  Integrable (bondDensity b η w u v) ∧
  (∀ᵐ x, Integrable (traceIntegrand b w u x)) ∧
  (∀ᵐ x, Integrable (traceIntegrand b w v x)) ∧
  Integrable (fun x => inner ℂ (traceValue b w v x) (traceValue b w u x))

def Represents (b : Basis) (κ η : ℝ) (w : ℝ → ℝ) (u A : Field) : Prop :=
  ∀ v, pairing v A = -elasticForm b κ η w u v

variable {w : ℝ → ℝ} {δ : ℝ}

theorem finite_form (h : Good δ w) (b : Basis) (η : ℝ) (u v : Field) :
    FiniteForm b η w u v :=
  ⟨fun z => (extension_inner b u v z).1,(stretch_action h b η u v).1,
    (trace_formula h b u).1,(trace_formula h b v).1,(bulk_action h b 0 η u v).1⟩

theorem physical_form (h : Good δ w) (b : Basis) (κ η : ℝ) (u : Field) :
    Represents b κ η w u (operator b κ η w u) := by
  intro v
  simp only [pairing,operator,Pi.add_apply,inner_add_right,Finset.sum_add_distrib]
  rw [(stretch_action h b η u v).2,(bulk_action h b κ η u v).2,elasticForm]
  abel

theorem pairing_unique {A B : Field} (h : ∀ v, pairing v A = pairing v B) : A = B := by
  funext i
  let v : Field := fun j => if i = j then A i - B i else 0
  have one (C : Field) : pairing v C = inner ℂ (A i - B i) (C i) := by
    rw [pairing,Finset.sum_eq_single i]
    · simp [v]
    · intro j _ hj
      simp [v,Ne.symm hj]
    · simp
  have he := h v
  rw [one,one] at he
  apply sub_eq_zero.mp
  apply (inner_self_eq_zero (𝕜 := ℂ)).mp
  rw [inner_sub_right,he,sub_self]

theorem unique (h : Good δ w) (b : Basis) (κ η : ℝ) (u : Field) :
    ∃! A : Field, Represents b κ η w u A := by
  have he := physical_form h b κ η u
  exact ⟨_,he,fun _ ha => pairing_unique fun v => (ha v).trans (he v).symm⟩

theorem distribution_test (h : Good δ w) (b : Basis) (κ η : ℝ) (u : Field)
    (ψ : Index → 𝓢(V, ℂ)) :
    (∑ i, represent (-1) (operator b κ η w u) i (conjugateTest (ψ i))) =
      -elasticForm b κ η w u (fun i => testData 1 (ψ i)) := by
  simp_rw [represent,realize_neg_eval]
  exact physical_form h b κ η u _

end NonLocalLib.Application.P4.Navier
