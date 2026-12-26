module

public import NonLocalLib.Application.E6LayerAligned
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# E6 · The unit-trace lifting belongs to the completion of separated tests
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

def chamber (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] [Nontrivial E]
    (hσ : σ ∈ Ioo (0:ℝ) 2) :=
  (Submodule.span ℝ {V : Space E | ∃ p f, V = mode hσ p f}).topologicalClosure

instance (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] [Nontrivial E]
    (hσ : σ ∈ Ioo (0:ℝ) 2) : CompleteSpace (chamber E hσ) := by
  unfold chamber
  infer_instance

theorem mode_mem (hσ : σ ∈ Ioo (0:ℝ) 2) (p : Height) (f : tests E) :
    mode hσ p f ∈ chamber E hσ :=
  Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨p,f,rfl⟩)

theorem flat_mem (hσ : σ ∈ Ioo (0:ℝ) 2) (p : Height) (f : tests E) :
    amplify E (column hσ p) (fourierMap E hσ f) ∈ chamber E hσ := by
  unfold chamber
  rw [← Submodule.orthogonal_orthogonal_eq_closure,Submodule.mem_orthogonal]
  intro H hH
  apply align hσ H p _ f
  exact fun q g => (Submodule.mem_orthogonal' _ _).mp hH _ (Submodule.subset_span ⟨q,g,rfl⟩)

theorem tensor_mem (hσ : σ ∈ Ioo (0:ℝ) 2) {P : Fiber} (hp : P ∈ profile hσ)
    (f : tests E) : amplify E P (fourierMap E hσ f) ∈ chamber E hσ := by
  let B := ((amplify E).flip (fourierMap E hσ f)).restrictScalars ℝ
  have h : core hσ ≤ (chamber E hσ).comap B.toLinearMap := by
    apply Submodule.span_le.mpr
    rintro _ ⟨p,rfl⟩
    exact flat_mem hσ p f
  have hc : IsClosed ((chamber E hσ).comap B.toLinearMap : Set Fiber) :=
    (show IsClosed (chamber E hσ : Set (Space E)) from isClosed_closure).preimage B.continuous
  exact closure_minimal (fun _ hx => h hx) hc hp

def lift (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] [Nontrivial E]
    (hσ : σ ∈ Ioo (0:ℝ) 2) : Sobolev E hσ →L[ℝ] Space E :=
  ((amplify E (Column.unit hσ)).restrictScalars ℝ).comp (Sobolev E hσ).subtypeL

theorem lift_mem (W : Sobolev E hσ) : lift E hσ W ∈ chamber E hσ := by
  have hc : IsClosed {W | lift E hσ W ∈ chamber E hσ} :=
    (show IsClosed (chamber E hσ : Set (Space E)) from isClosed_closure).preimage
      (lift E hσ).continuous
  have hs : range (intoClosure (fourierMap E hσ)) ⊆ {W | lift E hσ W ∈ chamber E hσ} := by
    rintro _ ⟨f,rfl⟩
    exact tensor_mem hσ (unit_mem hσ) f
  exact closure_minimal hs hc (dense_image _ W)

#print axioms lift_mem

end Layer

end NonLocalLib.Application.E6Continue
