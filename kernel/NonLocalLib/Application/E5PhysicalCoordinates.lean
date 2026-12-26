module

public import NonLocalLib.Application.E5PhysicalGradient
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# E5 · Isometry from physical gradients to boundary and interior coordinates

Take the completion of compact tensor sums in the physical Dirichlet
norm. The two coordinates are the homogeneous trace and the residual
in the height variable. Both the physical and the transformed
embeddings start from the same arbitrary finite combinations.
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
    [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] [Nontrivial E]
    {m a b r s : ℝ} {φ ψ : E → ℝ} {ξ z : E}
    {f g : State E} {U V : ℝ≥0 → State E}
    {J : Resolver (volume : Measure E)} {T : Flow (bounded (volume : Measure E))}


abbrev Atom (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] :=
  Height × tests E

abbrev SumTest (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] :=
  Atom E →₀ ℝ

abbrev Pair (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] [Nontrivial E] :=
  WithLp 2 (Ambient E)

variable (E)

def realSum : SumTest E →ₗ[ℝ] Field E :=
  Finsupp.linearCombination ℝ (fun z => gradient z.1 z.2)

def pairSum : SumTest E →ₗ[ℝ] Pair E :=
  Finsupp.linearCombination ℝ (fun z => WithLp.toLp 2 (elementary z.1 z.2))

def traceSum : SumTest E →ₗ[ℝ] tests E :=
  Finsupp.linearCombination ℝ (fun z => z.1.val 0 • z.2)

variable {E}

omit [Nontrivial E] in
theorem real_one (z : Atom E) :
    realSum E (Finsupp.single z 1) = gradient z.1 z.2 := by
  rw [realSum,Finsupp.linearCombination_single,one_smul]

theorem pair_one (z : Atom E) :
    pairSum E (Finsupp.single z 1) = WithLp.toLp 2 (elementary z.1 z.2) := by
  rw [pairSum,Finsupp.linearCombination_single,one_smul]

omit [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] [Nontrivial E] in
theorem trace_one (z : Atom E) :
    traceSum E (Finsupp.single z 1) = z.1.val 0 • z.2 := by
  rw [traceSum,Finsupp.linearCombination_single,one_smul]

theorem calibrate_one (a b : Atom E) :
    ⟪realSum E (Finsupp.single a 1),realSum E (Finsupp.single b 1)⟫ =
      ⟪pairSum E (Finsupp.single a 1),pairSum E (Finsupp.single b 1)⟫ := by
  rw [real_one,real_one,pair_one,pair_one,gradient_pair,WithLp.prod_inner_apply,
    WithLp.ofLp_toLp,WithLp.ofLp_toLp,add_comm (⟪_,_⟫ : ℝ) (⟪_,_⟫ : ℝ)]
  exact (dirichlet (stdOrthonormalBasis ℝ E) a.1 b.1 a.2 b.2).symm

theorem calibrate (a b : SumTest E) :
    ⟪realSum E a,realSum E b⟫ = ⟪pairSum E a,pairSum E b⟫ := by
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
      rw [real_inner_smul_left (realSum E X) (s • realSum E Y) r,
        real_inner_smul_right (realSum E X) (realSum E Y) s,
        real_inner_smul_left (pairSum E X) (s • pairSum E Y) r,
        real_inner_smul_right (pairSum E X) (pairSum E Y) s]
      exact congrArg (fun a => r * (s * a)) (calibrate_one x y)

theorem calibrated_norm (a : SumTest E) :
    ‖intoClosure (realSum E) a‖ = ‖intoClosure (pairSum E) a‖ := by
  change ‖realSum E a‖ = ‖pairSum E a‖
  rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _),
    ← real_inner_self_eq_norm_sq,← real_inner_self_eq_norm_sq,calibrate]

variable (E)

/-- Physical gradient space on the open half-space with the
Dirichlet norm. No Fourier data enter its definition. -/
abbrev Dir := (LinearMap.range (realSum E)).topologicalClosure

abbrev Chart := (LinearMap.range (pairSum E)).topologicalClosure

def coordinates : Dir E ≃ₗᵢ[ℝ] Chart E :=
  (LinearEquiv.refl ℝ (SumTest E)).extendOfIsometry
    (intoClosure (realSum E)) (intoClosure (pairSum E))
    (dense_image (realSum E)) (dense_image (pairSum E)) (fun a => (calibrated_norm a).symm)

variable {E}

theorem coordinates_sum (a : SumTest E) :
    coordinates E (intoClosure (realSum E) a) = intoClosure (pairSum E) a :=
  (LinearEquiv.refl ℝ (SumTest E)).extendOfIsometry_eq
    (intoClosure (realSum E)) (intoClosure (pairSum E))
    (dense_image (realSum E)) (dense_image (pairSum E)) (fun a => (calibrated_norm a).symm) a

#print axioms coordinates_sum

end NonLocalLib.Application.E5Physical
