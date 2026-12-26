module

public import NonLocalLib.Application.E6LayerGradient
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# E6 · Isometry of the physical and frequency completions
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

variable (E) (hσ : σ ∈ Ioo (0:ℝ) 2)

def realSum : SumTest E →ₗ[ℝ] E5Physical.Field E :=
  Finsupp.linearCombination ℝ (fun z => gradient hσ z.1 z.2)

def pairSum : SumTest E →ₗ[ℝ] Space E :=
  Finsupp.linearCombination ℝ (fun z => mode hσ z.1 z.2)

variable {E} {hσ : σ ∈ Ioo (0:ℝ) 2}

omit [Nontrivial E] in
theorem real_one (z : Atom E) :
    realSum E hσ (Finsupp.single z 1) = gradient hσ z.1 z.2 := by
  rw [realSum,Finsupp.linearCombination_single,one_smul]

theorem pair_one (z : Atom E) :
    pairSum E hσ (Finsupp.single z 1) = mode hσ z.1 z.2 := by
  rw [pairSum,Finsupp.linearCombination_single,one_smul]

theorem calibrate_one (a b : Atom E) :
    ⟪realSum E hσ (Finsupp.single a 1),realSum E hσ (Finsupp.single b 1)⟫ =
      ⟪pairSum E hσ (Finsupp.single a 1),pairSum E hσ (Finsupp.single b 1)⟫ := by
  rw [real_one,real_one,pair_one,pair_one,parseval]

theorem calibrate (a b : SumTest E) :
    ⟪realSum E hσ a,realSum E hσ b⟫ = ⟪pairSum E hσ a,pairSum E hσ b⟫ := by
  induction a using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => rw [map_add,map_add,inner_add_left,inner_add_left,ha,hb]
  | single x r =>
    induction b using Finsupp.induction_linear with
    | zero => simp
    | add a b ha hb => rw [map_add,map_add,inner_add_right,inner_add_right,ha,hb]
    | single y s =>
      have h (z : Atom E) (t : ℝ) :
          Finsupp.single z t = t • Finsupp.single z (1:ℝ) := by simp
      rw [h x r,h y s]
      simp only [map_smul]
      let X := Finsupp.single x (1:ℝ)
      let Y := Finsupp.single y (1:ℝ)
      rw [real_inner_smul_left (realSum E hσ X) (s • realSum E hσ Y) r,
        real_inner_smul_right (realSum E hσ X) (realSum E hσ Y) s,
        real_inner_smul_left (pairSum E hσ X) (s • pairSum E hσ Y) r,
        real_inner_smul_right (pairSum E hσ X) (pairSum E hσ Y) s]
      exact congrArg (fun a => r * (s * a)) (calibrate_one (hσ := hσ) x y)

theorem calibrated_norm (a : SumTest E) :
    ‖intoClosure (realSum E hσ) a‖ = ‖intoClosure (pairSum E hσ) a‖ := by
  change ‖realSum E hσ a‖ = ‖pairSum E hσ a‖
  rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _),
    ← real_inner_self_eq_norm_sq,← real_inner_self_eq_norm_sq,calibrate]

variable (E) (hσ : σ ∈ Ioo (0:ℝ) 2)

/-- Physical gradient space on the open half-space with the
weighted gradient norm. No Fourier data enter its definition. -/
abbrev Dir := (LinearMap.range (realSum E hσ)).topologicalClosure

abbrev Chart := (LinearMap.range (pairSum E hσ)).topologicalClosure

def coordinates : Dir E hσ ≃ₗᵢ[ℝ] Chart E hσ :=
  (LinearEquiv.refl ℝ (SumTest E)).extendOfIsometry
    (intoClosure (realSum E hσ)) (intoClosure (pairSum E hσ))
    (dense_image (realSum E hσ)) (dense_image (pairSum E hσ)) (fun a => (calibrated_norm (hσ := hσ) a).symm)

variable {E} {hσ : σ ∈ Ioo (0:ℝ) 2}

theorem coordinates_sum (a : SumTest E) :
    coordinates E hσ (intoClosure (realSum E hσ) a) = intoClosure (pairSum E hσ) a :=
  (LinearEquiv.refl ℝ (SumTest E)).extendOfIsometry_eq
    (intoClosure (realSum E hσ)) (intoClosure (pairSum E hσ))
    (dense_image (realSum E hσ)) (dense_image (pairSum E hσ)) (fun a => (calibrated_norm (hσ := hσ) a).symm) a


#print axioms coordinates_sum

end Layer

end NonLocalLib.Application.E6Continue
